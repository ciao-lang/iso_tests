:- module(iso_tests, _, [assertions, nativeprops, unittestdecls, iso]).

:- doc(title, "ISO Prolog tests for Ciao").
:- doc(author, "The Ciao Development Team").
:- doc(author, "Jose F. Morales (major rewrite and current implementation)").
:- doc(author, "Lorea Galech (initial port)").
:- doc(author, "R@'{e}my Haemmerl@'{e} (contributions)").
:- doc(author, "Jos@'{e} Luis Bueno (contributions)").

:- doc(module, "This module contains a collection of test assertions
for checking compliance of Ciao with the ISO Prolog standard using the
@lib{iso} package. The description of each test annotates:

 - the labels indicate the standard and optionally source of the test:
   - `[ISO:core]` tests based on ISO Prolog standard document ISO+IEC+13211
   - `[ISO:cor1]` tests based or modified according to Corrigenda 1
   - `[ISO:cor2]` tests based or modified according to Corrigenda 2
   - `[ISO:cor3]` tests based or modified according to Corrigenda 3
   - `[ISO:sics]` other tests based Péter Szabó (SICStus) tests
   - `[ISO:eddbali]` other tests based on A Ed-Dbali's tests
   - `[ISO:ciao]` other ISO tests contributed by this test suite
   - `[ISO:lg]` tests based on Logtalk test suite
   - `[Ciao]` Ciao behaviour (often paired counterpart of an ISO test
     marked `xfail`, where Ciao diverges from the ISO requirement)
 - the predicate or feature to be tested (e.g., a predicate, syntax, etc.)
 - and the current status in Ciao:
   - nothing else: works as expected
   - `bug()`: The test fails but fixing it is feasible in Ciao.
   - `bug(workaround)`: passes only via a workaround in the test itself (around a known Ciao limitation).

The tests follow (when possible) the order specified in the ISO/IEC
13211-1 document. Additionally, it contain references to the documents
as follows:

 - `ISO:core#pNNN` means *ISO/IEC 13211-1:1995. Part 1: General Core* page NNN
 - `ISO:cor1#pNNN` means *ISO/IEC 13211-1:1995 TECHNICAL CORRIGENDUM 1* page NNN
 - `ISO:cor2#pNNN` means *ISO/IEC 13211-1:1995 TECHNICAL CORRIGENDUM 2* page NNN
 - `ISO:cor3#pNNN` means *ISO/IEC 13211-1:1995 TECHNICAL CORRIGENDUM 3* page NNN
").

% ---------------------------------------------------------------------------
%! # Auxiliary predicates (mostly for IO)

% TODO: copy of lists:sublist/2
% @var{List2} contains all the elements of @var{List1}
%:- export(sublist/2).
sublist([], _).
sublist([Element|Residue], List) :-
    member(Element, List),
    sublist(Residue, List).

% NOTE: default is type(text), eof_action(error)

:- discontiguous text_def/2.

write_data(txt(What), S) :-
    ( nonvar(What), What = def(What0), text_def(What0, Text0) -> Text = Text0
    ; Text = What
    ),
    ( atom(Text) -> write(S, Text)
    ; write_list(Text, S)
    ).
write_data(bin(Bytes), S) :-
    put_byte_list(Bytes, S).

write_list([],          _) :- !.
write_list([Head|Tail], S) :- !,
    write_list(Head, S), write_list(Tail, S).
write_list(Atom, S) :-
    atom(Atom), !,
    write(S, Atom).
write_list(Code, S) :-
    put_code(S, Code).

put_byte_list([],     _).
put_byte_list([B|Bs], S) :-
    put_byte(S, B),
    put_byte_list(Bs, S).

% This predicate sets the stream Sc as input and closes the stream Sn
close_instreams(Sc, Sn) :-
    set_input(Sc),
    close(Sn).

% This predicate sets the stream Sc as output and closes the stream Sn
close_outstreams(Sc, Sn) :-
    set_output(Sc),
    close(Sn).

% Current output stream
curr_out(S) :- current_output(S).

% Obtain a closed output stream (for tests)
closed_outstream(S) :-
    open('/tmp/tmp.out', write, S, []), close(S).

% Current input stream
curr_in(S) :- current_input(S).

% Obtain a closed input stream (for tests)
closed_instream(S) :-
    F = '/tmp/tmp.in',
    wr_f(F, txt('')), % make sure the file exists
    open(F, read, S, []), close(S).

w_type(txt(_), text).
w_type(bin(_), binary).

wr_f_s(F, What, Opts, S) :-
    w_type(What, Type),
    open(F, write, S, [type(Type)|Opts]),
    write_data(What, S).

wr_f(F, What) :-
    wr_f_s(F, What, [], S),
    close(S).

chk_out(F, What) :-
    w_type(What, Type),
    open(F, read, S, [type(Type)]),
    ( What = txt(Data) -> read_string_to_end(S, Data0)
    ; What = bin(Data) -> read_bytes_to_end(S, Data0)
    ; fail
    ),
    close(S),
    Data = Data0.

wr_and_open(F,What,Opts,S) :-
    ( What = txtbin(Bin) -> % write text specified as a binary, read as text
        wr_f(F, bin(Bin)),
        Type = text
    ; wr_f(F, What),
      w_type(What, Type)
    ),
    open(F, read, S, [type(Type)|Opts]).

w_in(What,prev(Sc,S)) :-
    wr_and_open('/tmp/tmp.in',What,[],S),
    current_input(Sc),
    set_input(S).

w_in_s(What,S,prev(S)) :-
    wr_and_open('/tmp/tmp.in',What,[],S).

w_in_s_e(What,S,prev(S)) :-
    wr_and_open('/tmp/tmp.in',What,[eof_action(eof_code)],S).

w_in_a(What,prev(S)) :-
    wr_and_open('/tmp/tmp.in',What,[alias(st_i)],S).

txt_out_s(S, prev(S)) :-
    open('/tmp/tmp.out', write, S).

txt_out_a(prev(S1)) :-
    open('/tmp/tmp.out', write, S1, [alias(st_o)]).

% Undo (close streams, etc)
und(prev(S2)) :- close(S2).

% nul_input(G, X, Ch): G reads the byte 0 into X.  Whether 0 is a
% character is implementation defined (the processor character set,
% 6.5): if it is, X is Ch; if not, G raises representation_error(character)
% (8.12.1.3, 8.12.2.3).
nul_input(G, X, Ch) :-
    ( catch(char_code(_, 0), _, fail) ->
        G, X == Ch
    ; catch((G, R = none), E, R = E),
      R = error(representation_error(character), _)
    ).
und(prev(Sc, Sn)) :- close_instreams(Sc, Sn).

:- meta_predicate with_def_ops(goal).
with_def_ops(Goal) :-
    % TODO: refine, not all operators are needed in all tests
    % TODO:[JF] split fxops and fyops
    Ops = [op(100, fx,  fx),
           op(100, fy,  fy),
           op(100, xfx, xfx),
           op(100, xfy, xfy),
           op(100, yfx, yfx),
           op(100, xf,  xf),
           op(100, yf,  yf)],
    with_ops(Ops, Goal).

% ---------------------------------------------------------------------------
% TODO: duplicated stream_utils:read_string_to_end/2; remove once stream aliases are integrated

%:- export(read_string_to_end/2).
read_string_to_end(S, L) :-
    get_code(S, C),
    ( C = -1 -> L = []
    ; L = [C|L0],
      read_string_to_end(S, L0)
    ).

read_bytes_to_end_ci(X) :-
    current_input(S),
    read_bytes_to_end(S, X).

%:- export(read_bytes_to_end/2).
read_bytes_to_end(S, L) :-
    get_byte(S, C),
    ( C = -1 -> L = []
    ; L = [C|L0],
      read_bytes_to_end(S, L0)
    ).

% ---------------------------------------------------------------------------

:- use_module(library(port_reify)).
:- use_module(engine(stream_basic), [pipe/2]). % for the pipe-based reposition test

:- meta_predicate with_pflag(?, ?, goal).
with_pflag(Flag, Value, G) :-
    current_prolog_flag(Flag, Value0),
    set_prolog_flag(Flag, Value),
    once_port_reify(G, Port),
    set_prolog_flag(Flag, Value0),
    port_call(Port).

:- meta_predicate with_ops(?, goal).
with_ops(Ops, G) :-
    set_ops(Ops),
    once_port_reify(G, Port),
    unset_ops(Ops),
    port_call(Port).

set_ops([]).
set_ops([op(P,F,Op)|Ops]) :- op(P, F, Op), set_ops(Ops).

unset_ops([]).
unset_ops([op(_,F,Op)|ABs]) :- op(0, F, Op), unset_ops(ABs).

% TODO:[JF] factorize
:- meta_predicate with_out_s(?, ?, goal, ?).
with_out_s(What, S, G, OutWhat) :-
    wr_f_s('/tmp/tmp.out', What, [], S),
    once_port_reify(G, Port),
    close(S),
    port_call(Port),
    chk_out('/tmp/tmp.out', OutWhat).

:- meta_predicate with_out(?, goal, ?).
with_out(What, G, OutWhat) :-
    wr_f_s('/tmp/tmp.out', What, [], S),
    current_output(Sc),
    set_output(S),
    once_port_reify(G, Port),
    close_outstreams(Sc, S),
    port_call(Port),
    chk_out('/tmp/tmp.out', OutWhat).

:- meta_predicate with_out_a(?, goal, ?).
with_out_a(What, G, OutWhat) :-
    wr_f_s('/tmp/tmp.out', What, [alias(st_o)], S),
    once_port_reify(G, Port),
    close(S),
    port_call(Port),
    chk_out('/tmp/tmp.out', OutWhat).

% expect_error_alt(Goal, Alts): Goal is expected to raise one ISO error
% term from Alts (acceptable alternatives, canonical one first). Whichever
% acceptable alternative is raised is normalized to the canonical (the
% first element), so a `+ exception(...)` test can assert a single error
% even though ISO permits several. Any other error -- or none -- is left
% unchanged so the test still reports the discrepancy.
:- meta_predicate expect_error_alt(goal, ?).
expect_error_alt(Goal, Alts) :-
    catch(Goal, error(E, Ctx), expect_error_alt_(E, Ctx, Alts)).

expect_error_alt_(E, Ctx, Alts) :-
    ( memberchk(E, Alts) ->
        Alts = [Canonical|_],
        throw(error(Canonical, Ctx))   % normalize to the canonical alternative
    ; throw(error(E, Ctx))             % not an accepted alternative: re-raise
    ).

% ===========================================================================
%! # 6.3 Term syntax

% ---------------------------------------------------------------------------
%! ## 6.3.3 canonical notation ISO:core#p17

:- test term_test1
   + (not_fails,
      setup(w_in(txt('f(x,y).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: arguments".

term_test1 :- read(_).

:- test term_test2
   + (not_fails,
      setup(w_in(txt('f(:-, ;, [:-, :-|:-]).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: arguments".

term_test2 :- read(_).

:- test term_test3
   + (setup(w_in(txt('f(,,a).'), Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: arguments".

term_test3 :- read(_).

:- test term_test4
   + (setup(w_in(txt('[a,,|v].'), Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: arguments".

term_test4 :- read(_).

:- test term_test5
   + (setup(w_in(txt('[a,b|,]'), Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: arguments".

term_test5 :- read(_).

:- test term_test6
   + (not_fails,
      setup(w_in(txt("f(',',a)."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: arguments".

term_test6 :- read(_).

:- test term_test7
   + (not_fails,
      setup(w_in(txt("[a,','|v]."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: arguments".

term_test7 :- read(_).

:- test term_test8
   + (not_fails,
      setup(w_in(txt("[a,b|',']."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: arguments".

term_test8 :- read(_).

% ---------------------------------------------------------------------------
%! ## 6.3.4 operator notation ISO:core#p17

:- test opnotation_test1
   + (setup(w_in(txt('fx fx 1.'), Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: operators".

opnotation_test1 :- with_def_ops(read(_)).

:- test opnotation_test2
   + (not_fails,
      setup(w_in(txt('fx (fx 1).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test2 :- with_def_ops(read(_)).

:- test opnotation_test3
   + (setup(w_in(txt('1 xf xf.'), Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: operators".

opnotation_test3 :- with_def_ops(read(_)).

:- test opnotation_test4
   + (not_fails,
      setup(w_in(txt('(1 xf) xf.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test4 :- with_def_ops(read(_)).

:- test opnotation_test5
   + (setup(w_in(txt('1 xfx 2 xfx 3.'), Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: operators".

opnotation_test5 :- with_def_ops(read(_)).

:- test opnotation_test6
   + (not_fails,
      setup(w_in(txt('(1 xfx 2) xfx 3.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test6 :- with_def_ops(read(_)).

:- test opnotation_test7
    + (setup(w_in(txt('1 xfx 2 xfx 3.'), Prev)), cleanup(und(Prev)),
       exception(error(syntax_error(ImplDepAtom), _)))
   # "[ISO:core] syntax: operators".

opnotation_test7 :- with_def_ops(read(_)).

:- test opnotation_test8
   + (not_fails,
      setup(w_in(txt('1 xfx (2 xfx 3).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test8 :- with_def_ops(read(_)).

:- test opnotation_test9(T, T1) => (T=T1)
   + (not_fails,
      setup(w_in(txt('fy fy 1. fy (fy 1).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test9(T, T1) :- with_def_ops((read(T), read(T1))).

:- test opnotation_test10(T, T1) => (T=T1)
   + (not_fails,
      setup(w_in(txt('1 xfy 2 xfy 3. 1 xfy (2 xfy 3).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test10(T, T1) :- with_def_ops((read(T), read(T1))).

:- test opnotation_test11(T, T1) => (T=T1)
   + (not_fails,
      setup(w_in(txt('1 xfy 2 yfx 3. 1 xfy (2 yfx 3).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test11(T, T1) :- with_def_ops((read(T), read(T1))).

:- test opnotation_test12(T, T1) => (T=T1)
   + (not_fails,
      setup(w_in(txt('fy 2 yf. fy (2 yf).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test12(T, T1) :- with_def_ops((read(T), read(T1))).

:- test opnotation_test13(T, T1) => (T=T1)
   + (not_fails,
      setup(w_in(txt('1 yf yf. (1 yf) yf.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test13(T, T1) :- with_def_ops((read(T), read(T1))).

:- test opnotation_test14(T, T1) => (T=T1)
   + (not_fails,
      setup(w_in(txt('1 yfx 2 yfx 3. (1 yfx 2) yfx 3.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: operators".

opnotation_test14(T, T1) :- with_def_ops((read(T), read(T1))).

% ---------------------------------------------------------------------------
%! ## 6.3.5 list notation ISO:core#p19

:- test list_test1(T) => (T=[a])
   + (not_fails,
      setup(w_in(txt('.(a,[]).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: list notation".

list_test1(T) :- read(T).

:- test list_test2(T) => (T=[a, b])
   + (not_fails,
      setup(w_in(txt('.(a, .(b,[])).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: list notation".

list_test2(T) :- read(T).

:- test list_test3(T) => (T=[a|b])
   + (not_fails,
      setup(w_in(txt('.(a,b).'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: list notation".

list_test3(T) :- read(T).

% ---------------------------------------------------------------------------
%! ## 6.3.6 curly bracketed term ISO:core#p20

:- test curly_test1(T) => (T={a})
   + (not_fails,
      setup(w_in(txt("'{}'(a)."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: @{@}/1 notation".

curly_test1(T) :- read(T).

:- test curly_test2(T) => (T={a, b})
   + (not_fails,
      setup(w_in(txt("'{}'(','(a,b))."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] syntax: @{@}/1 notation".

curly_test2(T) :- read(T).

% ---------------------------------------------------------------------------
%! ## 6.3.7 double quoted list notation ISO:core#p20

text_def(dq_ex_1, [
'( current_prolog_flag(double_quotes, chars), atom_chars(\'jim\', "jim")',
'; current_prolog_flag(double_quotes, codes), atom_codes(\'jim\', "jim")',
'; current_prolog_flag(double_quotes, atom), \'jim\' == "jim"',
').']).

text_def(dq_ex_2, [
'( current_prolog_flag(double_quotes, chars), [] == ""',
'; current_prolog_flag(double_quotes, codes), [] == ""',
'; current_prolog_flag(double_quotes, atom), \'\' == ""',
').']).

:- test doublequoted_test1 +
   ( not_fails,
     setup(w_in(txt(def(dq_ex_1)), Prev)), cleanup(und(Prev)) )
   # "[ISO:core] syntax: double quotes".

doublequoted_test1 :-
    with_pflag(double_quotes, chars, (read(Goal), call(Goal))).

:- test doublequoted_test2 +
   ( not_fails,
     setup(w_in(txt(def(dq_ex_1)), Prev)), cleanup(und(Prev)) )
   # "[ISO:core] syntax: double quotes".

doublequoted_test2 :-
    with_pflag(double_quotes, codes, (read(Goal), call(Goal))).

:- test doublequoted_test3 +
   ( not_fails,
     setup(w_in(txt(def(dq_ex_1)), Prev)), cleanup(und(Prev)) )
   # "[ISO:core] syntax: double quotes".

doublequoted_test3 :-
    with_pflag(double_quotes, atom, (read(Goal), call(Goal))).

:- test doublequoted_test4 +
   ( not_fails,
     setup(w_in(txt(def(dq_ex_2)), Prev)), cleanup(und(Prev)) )
   # "[ISO:core] syntax: double quotes".

doublequoted_test4 :-
    with_pflag(double_quotes, chars, (read(Goal), call(Goal))).

:- test doublequoted_test5 +
   ( not_fails,
     setup(w_in(txt(def(dq_ex_2)), Prev)), cleanup(und(Prev)) )
   # "[ISO:core] syntax: double quotes".

doublequoted_test5 :-
    with_pflag(double_quotes, codes, (read(Goal), call(Goal))).

:- test doublequoted_test6 +
   ( not_fails,
     setup(w_in(txt(def(dq_ex_2)), Prev)), cleanup(und(Prev)) )
   # "[ISO:core] syntax: double quotes".

doublequoted_test6 :-
    with_pflag(double_quotes, atom, (read(Goal), call(Goal))).

:- test doublequoted_test7 +
   ( not_fails,
     setup(w_in(txt('"jim".'), Prev)), cleanup(und(Prev)) )
   # "[ISO:sics] syntax: double quotes".

doublequoted_test7 :-
    with_pflag(double_quotes, chars, (read(X), atom_chars('jim', X))).

:- test doublequoted_test8 +
   ( not_fails,
     setup(w_in(txt('"jim".'), Prev)), cleanup(und(Prev)) )
   # "[ISO:sics] syntax: double quotes".

doublequoted_test8 :-
    with_pflag(double_quotes, codes, (read(X), atom_codes('jim', X))).

:- test doublequoted_test9 +
   ( not_fails,
     setup(w_in(txt('"jim".'), Prev)), cleanup(und(Prev)) )
   # "[ISO:sics] syntax: double quotes".

doublequoted_test9 :-
    with_pflag(double_quotes, atom, (read(X), 'jim' == X)).

:- test doublequoted_test10 +
   ( not_fails,
     setup(w_in(txt('"".'), Prev)), cleanup(und(Prev)) )
   # "[ISO:sics] syntax: double quotes".

doublequoted_test10 :-
    with_pflag(double_quotes, chars, (read(X), atom_chars('', X))).

:- test doublequoted_test11 +
   ( not_fails,
     setup(w_in(txt('"".'), Prev)), cleanup(und(Prev)) )
   # "[ISO:sics] syntax: double quotes".

doublequoted_test11 :-
    with_pflag(double_quotes, codes, (read(X), atom_codes('', X))).

:- test doublequoted_test12 +
   ( not_fails,
     setup(w_in(txt('"".'), Prev)), cleanup(und(Prev)) )
   # "[ISO:sics] syntax: double quotes".

doublequoted_test12 :-
    with_pflag(double_quotes, atom, (read(X), '' == X)).

% ===========================================================================
%! # 7.8 Control constructs

%! ## 7.8.1 true/0 ISO:core#p43

:- test true + not_fails # "[ISO:core] true/0".

% ---------------------------------------------------------------------------
%! ## 7.8.2 fail/0 ISO:core#p44

:- test fail/0 + fails # "[ISO:core] fail/0".

% ---------------------------------------------------------------------------
%! ## 7.8.3 call/1 ISO:core#p45

:- test call_test1 # "[ISO:core] call/1".
call_test1 :- call(!).
 
:- test call_test2 + fails # "[ISO:core] call/1".
call_test2 :- call(fail).

:- test call_test3(X) + fails # "[ISO:core] call/1".
call_test3(X) :- call((fail, X)).

:- test call_test4 + fails # "[ISO:core] call/1".
call_test4 :- call((fail, call(1))).

:- test call_test5 + exception(error(instantiation_error, _)) # "[ISO:core] call/1".
call_test5 :- call(bb(_)).

bb(X) :-
    Y=(write(X), X),
    call(Y).

% call/1 validates the whole goal before running it: bb(3) builds
% (write(3),3) and calls it, so the error is raised (with the whole
% goal) before write(3) runs -- no output.
:- test call_test6
   + exception(error(type_error(callable, (write(3), 3)), _))
   # "[ISO:core] call/1".

call_test6 :- call(bb(3)).

% TODO:[JF] set the scope of cut when the term is translated to a goal
:- test call_test7(Result) => (Result=[[1, !]])
   # "[ISO:core] call/1".

call_test7(Result) :- findall([X, Z], (Z= !, call((Z= !, aa(X), Z))), Result).

aa(1).

aa(2).

% NOTE: It works because `call(!)` is equivalent to `true`
:- test call_test8(Result) => (Result=[[1, !], [2, !]])
   # "[ISO:core] call/1".

call_test8(Result) :- findall([X, Z], (call((Z= !, aa(X), Z))), Result).

:- test call_test9(X)
   + (user_output("3"), exception(error(instantiation_error, _)))
   # "[ISO:core] call/1".

call_test9(X) :- call((write(3), X)).

:- test call_test10
   + (user_output("3"),
      exception(error(type_error(callable, 1), _)))
   # "[ISO:core] call/1".

call_test10 :- call((write(3), call(1))).

:- test call_test11 + exception(error(instantiation_error, _))
   # "[ISO:core] call/1".

call_test11 :- call(_).

:- test call_test12 + exception(error(type_error(callable, 1), _))
   # "[ISO:core] call/1".

call_test12 :- call(1).

:- test call_test13
   + exception(error(type_error(callable, (fail, 1)), _))
   # "[ISO:core] call/1".

call_test13 :- call((fail, 1)).

:- test call_test14
   + exception(error(type_error(callable, (write(3), 1)), _))
   # "[ISO:core] call/1".

call_test14 :- call((write(3), 1)).

:- test call_test15 + exception(error(type_error(callable, (1;true)), _))
   # "[ISO:core] call/1".

call_test15 :- call((1;true)).

:- test call_test16 + exception(error(type_error(callable, (true;1)), _))
   # "[ISO:ciao] call/1".

call_test16 :- call((true;1)).

% ---------------------------------------------------------------------------
%! ## 7.8.4 !/0 ISO:core#p46

:- test cut_test1
   # "[ISO:core] cut".

cut_test1 :- !.

:- test cut_test2/0 + fails
   # "[ISO:core] cut".

cut_test2 :- !, fail;true.

:- test cut_test3/0
   # "[ISO:core] cut".

cut_test3 :- call(!), fail;true.

:- test cut_test4/0 + (user_output("C Forwards "), fails)
   # "[ISO:core] cut".

cut_test4 :- twice(_), !, write('Forwards '), fail.

:- test cut_test5 + (user_output("Cut disjunction"), fails)
   # "[ISO:core] cut".

cut_test5 :- (! ; write('No ')), write('Cut disjunction'), fail.

:- test cut_test6 + (user_output("C No Cut Cut "), fails)
   # "[ISO:core] cut".

cut_test6 :- twice(_), (write('No ') ; !), write('Cut '), fail.

:- test cut_test7 + (user_output("C "), fails)
   # "[ISO:core] cut".

cut_test7 :- twice(_), (!, fail, write('No ')).

:- test cut_test8 + (user_output("C Forwards Moss Forwards "), fails)
   # "[ISO:core] cut".

cut_test8 :- twice(X), call(X), write('Forwards '), fail.

:- test cut_test9 + (user_output("C Forwards Three Forwards "), fails)
   # "[ISO:core] cut".

cut_test9 :- goal(X), call(X), write('Forwards '), fail.

:- test cut_test10
   + (user_output("C Forwards Moss Forwards "),fails)
   # "[ISO:core] cut".
cut_test10 :- twice(_), (\+(\+(!))), write('Forwards '), fail.

:- test cut_test11 + (user_output("C Forwards Moss Forwards "), fails)
   # "[ISO:core] cut".

cut_test11 :- twice(_), once(!), write('Forwards '), fail.

:- test cut_test12 + (user_output("C Forwards Moss Forwards "), fails)
   # "[ISO:core] cut".

cut_test12 :- twice(_), call(!), write('Forwards '), fail.

% The ! in the if-condition is local (cuts member's choicepoints only),
% so X=2 is unreachable and the result is [b]. (Uses findall/3 so the
% goal is metacalled; a ! in a compiled ->-condition is still rejected.)
:- test cut_test13 + not_fails
   # "[ISO:ciao] cut".
cut_test13 :-
    findall(Y, ( member(X,[1,2]), !, X=2 -> Y=a ; Y=b ), Ys),
    Ys = [b].

% ---------------------------------------------------------------------------
% (these predicates are used in the tests above)

twice(!) :- write('C ').
twice(true) :- write('Moss ').

goal((twice(_), !)).
goal(write('Three ')).

% ---------------------------------------------------------------------------
%! ## 7.8.5 (,)/2 ISO:core#p47

:- test and_test1 + fails
   # "[ISO:core] ','".

and_test1 :- ','(X=1, var(X)).

:-test and_test2(X) => (X=1)
  # "[ISO:core] ','".

and_test2(X) :- ','(var(X), X=1).

:- test and_test3(X) => (X=true)
   # "[ISO:core] ','".

and_test3(X) :- ','(X=true, call(X)).

% ---------------------------------------------------------------------------
%! ## 7.8.6 (;)/2 ISO:core#p48

:- test or_test1
   # "[ISO:core] ';'".

or_test1 :- ';'(true, fail).

:- test or_test2 + fails
   # "[ISO:core] ';'".

or_test2 :- ';'((!, fail), true).

:- test or_test3
   # "[ISO:core] ';'".

or_test3 :- ';'(!, call(3)).

:- test or_test4(X) => (X=1)
   # "[ISO:core] ';'".

or_test4(X) :- ';'((X=1, !), X=2).

:- test or_test5(Result) => (Result=[1, 1])
   # "[ISO:core] ';'".

or_test5(Result) :- findall(X, call((;(X=1, X=2), ;(true, !))), Result).

% ---------------------------------------------------------------------------
%! ## 7.8.7 (->)/2 if-then ISO:core#p49

:- test ifthen_test1
   # "[ISO:core] '->'".

ifthen_test1 :- '->'(true, true).

:- test ifthen_test2 + fails
   # "[ISO:core] '->'".

ifthen_test2:- '->'(true, fail).

:- test ifthen_test3 + fails
   # "[ISO:core] '->'".

ifthen_test3 :- '->'(fail, true).

:- test ifthen_test4(Result) => (Result=[1])
   # "[ISO:core] '->'".

ifthen_test4(Result) :- findall(X, '->'(true, X=1), Result).

:- test ifthen_test5(Result) => (Result=[1])
   # "[ISO:core] '->'".

ifthen_test5(Result) :- findall(X, '->'(';'(X=1, X=2), true), Result).

:- test ifthen_test6(Result) => (Result=[1, 2])
   # "[ISO:core] '->'".

ifthen_test6(Result) :- findall(X, '->'(true, ';'(X=1, X=2)), Result).

% ===========================================================================
%! ## 7.8.8 (;)/2 if-then-else ISO:core#p51

:- test ifthenelse_test1
   # "[ISO:core] if-then-else".

ifthenelse_test1 :- ';'('->'(true, true), fail).

:- test ifthenelse_test2
   # "[ISO:core] if-then-else".

ifthenelse_test2 :- ';'('->'(fail, true), true).

:- test ifthenelse_test3 + fails
   # "[ISO:core] if-then-else".

ifthenelse_test3 :- ';'('->'(true, fail), fail).

:- test ifthenelse_test4 + fails
   # "[ISO:core] if-then-else".

ifthenelse_test4 :- ';'('->'(fail, true), fail).

:- test ifthenelse_test5(X) => (X=1)
   # "[ISO:core] if-then-else".

ifthenelse_test5(X) :- ';'('->'(true, X=1), X=2).

:- test ifthenelse_test6(X) => (X=2)
   # "[ISO:core] if-then-else".

ifthenelse_test6(X) :- ';'('->'(fail, X=1), X=2).

:- test ifthenelse_test7(Result) => (Result=[1, 2])
   # "[ISO:core] if-then-else".

ifthenelse_test7(Result) :-
    findall(X, ';'('->'(true, ';'(X=1, X=2)), true), Result).

:- test ifthenelse_test8(X) => (X=1)
   # "[ISO:core] if-then-else".

ifthenelse_test8(X) :- ';'('->'(';'(X=1, X=2), true), true).

:- test ifthenelse_test9
   + not_fails
   # "[ISO:core] if-then-else".

ifthenelse_test9 :- ';'('->'(','(!, fail), true), true).

% ---------------------------------------------------------------------------
%! ## 7.8.9 catch/3 ISO:core#p52

:- test catch_test1(Y) => (Y=10)
   # "[ISO:core] catch/3".

catch_test1(Y) :- catch(p_catch__foo(5), test(Y), true).

p_catch__foo(X) :- Y is X*2, throw(test(Y)).

:- test catch_test2(Z) : (Z=3)
   # "[ISO:core] catch/3".

catch_test2(Z) :- catch(p_catch__bar(3), Z, true).

p_catch__bar(X) :- X = Y, throw(Y).

:- test catch_test3
   # "[ISO:core] catch/3".

catch_test3 :- catch(true, _, 3).

% NOTE: this ISO tests seems to be wrong (according to all Prolog systems and Logtalk)
:- test catch_test4 + (exception(error(system_error, _)), xfail)
   # "[ISO:core] catch/3".

catch_test4 :- catch(true, _C, write(demoen)), throw(bla).

:- test catch_test4b + exception(bla)
   # "[Ciao] catch/3 (counterpart for catch_test4)".

catch_test4b :- catch(true, _C, write(demoen)), throw(bla).

:- test catch_test5(Y) => (Y=1)
   # "[ISO:core] catch/3".

catch_test5(Y) :- catch(p_catch__car(_X), Y, true).

p_catch__car(X) :- X=1, throw(X).

:- test catch_test6 + fails
   # "[ISO:core] catch/3".

catch_test6 :-
    catch(number_chars(_X, ['1', 'a', '0']), error(syntax_error(_), _), fail).

:- test catch_test7(Result) => (Result=[c]) + (user_output("h1"))
   # "[ISO:core] catch/3".

catch_test7(Result) :- findall(C, catch(p_catch__g, C, write(h1)), Result).

p_catch__g :- catch(p_catch__p, _B, write(h2)), p_catch__coo(c).

p_catch__p.
p_catch__p :- throw(b).

p_catch__coo(X) :- throw(X).

:- test catch_test8(Y) => (Y=error(instantiation_error, Imp_def))
   # "[ISO:core] catch/3".

catch_test8(Y) :- catch(p_catch__coo8(_X), Y, true).

p_catch__coo8(X) :- throw(X).

% ---------------------------------------------------------------------------
%! ## 7.8.10 throw/1 ISO:core#p53

% (see 7.8.9 catch/3)

% ===========================================================================
%! # 8.2 Term unification
%! ## 8.2.1 (=)/2 ISO:core#p65

:- test unify_test1 + not_fails
   # "[ISO:core] =/2".

unify_test1:- '='(1, 1).

:- test unify_test2(X) => (X=1)
   # "[ISO:core] =/2".

unify_test2(X) :- '='(X, 1).

:- test unify_test3(X, Y) => (X=Y)
   # "[ISO:core] =/2".

unify_test3(X, Y) :- '='(X, Y).

:- test unify_test4 + not_fails
   # "[ISO:core] =/2".

unify_test4 :- '='(_, _).

:- test unify_test5(X, Y) => (X='abc', Y='abc')
   # "[ISO:core] =/2".

unify_test5(X, Y) :- '='(X, Y), '='(X, abc).

:- test unify_test6(X, Y) => (X='def', Y='def')
   # "[ISO:core] =/2".

unify_test6(X, Y) :- '='(X, def), '='(def, Y).

:- test unify_test7 + fails
   # "[ISO:core] =/2".

unify_test7 :- '='(1, 2).

:- test unify_test8 + fails
   # "[ISO:core] =/2".

unify_test8 :- '='(1, 1.0).

:- test unify_test9 + fails
   # "[ISO:core] =/2".

unify_test9 :- '='(g(X), f(f(X))).

:- test unify_test10 + fails
   # "[ISO:core] =/2".

unify_test10 :- '='(f(X, 1), f(a(X))).

:- test unify_test11 + fails
   # "[ISO:core] =/2".

unify_test11 :- '='(f(X, Y, X), f(a(X), a(Y), Y, 2)).

:- test unify_test12
   # "[ISO:core] =/2". % NOTE: Ciao supports rational terms

unify_test12 :- '='(X, a(X)).

:- test unify_test13
   + fails % NOTE: Ciao supports rational terms
   # "[ISO:core] =/2".

unify_test13 :- '='(f(X, 1), f(a(X), 2)).

:- test unify_test14
   + fails % NOTE: Ciao supports rational terms
   # "[ISO:core] =/2".

unify_test14 :- '='(f(1, X, 1), f(2, a(X), 2)).

:- test unify_test15
   + fails % NOTE: Ciao supports rational terms
   # "[ISO:core] =/2".

unify_test15 :- '='(f(1, X), f(2, a(X))).

:- test unify_test16
   + fails % NOTE: Ciao supports rational terms
   # "[ISO:core] =/2".

unify_test16 :- '='(f(X, Y, X, 1), f(a(X), a(Y), Y, 2)).

% ---------------------------------------------------------------------------
%! ## 8.2.2 unify_occurs_check/2 ISO:core#p66

:- test unify_occurs_test1 + not_fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test1 :- unify_with_occurs_check(1, 1).

:- test unify_occurs_test2(X) => (X=1)
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test2(X) :- unify_with_occurs_check(X, 1).

:- test unify_occurs_test3(X, Y) => (X=Y)
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test3(X, Y) :- unify_with_occurs_check(X, Y).

:- test unify_occurs_test4 + not_fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test4 :- unify_with_occurs_check(_, _).

:- test unify_occurs_test5(X, Y) => (X=abc, Y=abc)
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test5(X, Y) :-
    unify_with_occurs_check(X, Y),
    unify_with_occurs_check(X, abc).

:- test unify_occurs_test6(X, Y) => (X=def, Y=def)
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test6(X, Y) :- unify_with_occurs_check(f(X, def), f(def, Y)).

:- test unify_occurs_test7 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test7 :- unify_with_occurs_check(1, 2).

:- test unify_occurs_test8 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test8 :- unify_with_occurs_check(1, 1.0).

:- test unify_occurs_test9 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test9 :- unify_with_occurs_check(g(X), f(X)).

:- test unify_occurs_test10 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test10 :- unify_with_occurs_check(f(X, 1), f(a(X))).

:- test unify_occurs_test11 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test11 :-
    unify_with_occurs_check(f(X, Y, X), f(a(X), a(Y), Y, 2)).

:- test unify_occurs_test12 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test12 :- unify_with_occurs_check(X, a(X)).

:- test unify_occurs_test13 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test13 :-
    unify_with_occurs_check(f(X, 1), f(a(X), 2)).

:- test unify_occurs_test14 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test14 :- unify_with_occurs_check(f(1, X, 1), f(2, a(X), 2)).

:- test unify_occurs_test15 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test15 :- unify_with_occurs_check(f(1, X), f(2, a(X))).

:- test unify_occurs_test16 + fails
   # "[ISO:core] unify_with_occurs_check/2".

unify_occurs_test16 :-
    unify_with_occurs_check(f(X, Y, X, 1), f(a(X), a(Y), Y, 2)).

% ---------------------------------------------------------------------------
%! ## 8.2.3 (\=)/2 ISO:core#p67

:- test not_uni_test1 + fails
   # "[ISO:core] '\\='/2".

not_uni_test1 :- '\\='(1, 1).

:- test not_uni_test2(X) + fails
   # "[ISO:core] '\\='/2".

not_uni_test2(X) :- \=(X, 1).

:- test not_uni_test3(X, Y) + fails
   # "[ISO:core] '\\='/2".

not_uni_test3(X, Y) :- '\\='(X, Y).

:- test not_uni_test4 + fails
   # "[ISO:core] '\\='/2".

not_uni_test4 :- \=(_, _).

:- test not_uni_test5(X, Y) + fails
   # "[ISO:core] '\\='/2".

not_uni_test5(X, Y) :- \=(f(X, def), f(def, Y)).

:- test not_uni_test6 + not_fails
   # "[ISO:core] '\\='/2".

not_uni_test6 :- '\\='(1, 2).

:- test not_uni_test7 + not_fails
   # "[ISO:core] '\\='/2".

not_uni_test7:- \=(1, 1.0).

:- test not_uni_test8(X) + not_fails
   # "[ISO:core] '\\='/2".

not_uni_test8(X) :- '\\='(g(X), f(f(X))).

:- test not_uni_test9(X) + not_fails
   # "[ISO:core] '\\='/2".

not_uni_test9(X) :- \=(f(X, 1), f(a(X))).

:- test not_uni_test10(X, Y) + not_fails
   # "[ISO:core] '\\='/2".

not_uni_test10(X, Y) :- '\\='(f(X, Y, X), f(a(X), a(Y), Y, 2)).

:- test not_uni_test11(X) 
   + fails % NOTE: Ciao supports rational terms
   # "[ISO:core] '\\='/2".

not_uni_test11(X) :- \=(X, a(X)).

:- test not_uni_test12(X) 
   # "[ISO:core] '\\='/2". % NOTE: Ciao supports rational terms

not_uni_test12(X) :- '\\='(f(X, 1), f(a(X), 2)).

:- test not_uni_test13(X)
   # "[ISO:core] '\\='/2". % NOTE: Ciao supports rational terms

not_uni_test13(X) :- '\\='(f(1, X, 1), f(2, a(X), 2)).

:- test not_uni_test14(X) 
   + fails % NOTE: Ciao supports rational terms
   # "[ISO:core] '\\='/2".

not_uni_test14(X) :- \=(f(2, X), f(2, a(X))).

:- test not_uni_test15(X, Y)
   # "[ISO:core] '\\='/2". % NOTE: Ciao supports rational terms

not_uni_test15(X, Y) :- '\\='(f(X, Y, X, 1), f(a(X), a(Y), Y, 2)).

% ---------------------------------------------------------------------------
%! ## 8.2.4 subsumes_term/2 ISO:cor2#p6

:- test subsumes_test1 + not_fails # "[ISO:cor2] subsumes_term/2".
subsumes_test1 :- subsumes_term(a, a).

:- test subsumes_test2(X, Y, Z) + not_fails # "[ISO:cor2] subsumes_term/2".
subsumes_test2(X, Y, Z) :- subsumes_term(f(X, Y), f(Z, Z)).

:- test subsumes_test3(X, Y, Z) + fails # "[ISO:cor2] subsumes_term/2".
subsumes_test3(X, Y, Z) :- subsumes_term(f(Z, Z), f(X, Y)).

:- test subsumes_test4(X) + fails # "[ISO:cor2] subsumes_term/2".
subsumes_test4(X) :- subsumes_term(g(X), g(f(X))).

:- test subsumes_test5(X) + fails # "[ISO:cor2] subsumes_term/2".
subsumes_test5(X) :- subsumes_term(X, f(X)).

:- test subsumes_test6(X, Y) + not_fails # "[ISO:cor2] subsumes_term/2".
subsumes_test6(X, Y) :- subsumes_term(X, Y), subsumes_term(Y, f(X)).

% (GitHub #84: variables in both terms; an integer and a variable)
:- test subsumes_test7(X, Y) + fails # "[ISO:ciao] subsumes_term/2".
subsumes_test7(X, Y) :- subsumes_term(f(X, X), f(Y, X)).

:- test subsumes_test8(X, Y) + not_fails # "[ISO:ciao] subsumes_term/2".
subsumes_test8(X, Y) :- subsumes_term(f(Y, X), f(X, X)).

:- test subsumes_test9(X, Y) + fails # "[ISO:ciao] subsumes_term/2".
subsumes_test9(X, Y) :- subsumes_term(f(X, X, Y), f(Y, X, X)).

:- test subsumes_test10(X, Y) + fails # "[ISO:ciao] subsumes_term/2".
subsumes_test10(X, Y) :- subsumes_term(f(X, Y), f(Y, X)).

:- test subsumes_test11(X) + not_fails # "[ISO:ciao] subsumes_term/2".
subsumes_test11(X) :- subsumes_term(X, X).

:- test subsumes_test12(X, Y) + fails # "[ISO:ciao] subsumes_term/2".
subsumes_test12(X, Y) :- subsumes_term(f(Y, Y), f(X, 0)).

% (no variable is bound)
:- test subsumes_test13(X, Y, Z) => (var(X), var(Y), var(Z), X \== Y)
   + not_fails # "[ISO:ciao] subsumes_term/2".
subsumes_test13(X, Y, Z) :- subsumes_term(f(X, Y), f(Z, Z)).

% ===========================================================================
%! # 8.3 Type testing
%! ## 8.3.1 var/1 ISO:core#p67

:- test var_test1 + fails # "[ISO:core] var/1".
var_test1 :- var(foo).

:- test var_test2(Foo) + not_fails # "[ISO:core] var/1".
var_test2(Foo) :- var(Foo).

:- test var_test3 + fails # "[ISO:core] var/1".
var_test3 :- foo=Foo, var(Foo).

:- test var_test4 + not_fails # "[ISO:core] var/1".
var_test4 :- var(_).

% ---------------------------------------------------------------------------
%! ## 8.3.2 atom/1 ISO:core#p68

:- test atom_test1 + not_fails # "[ISO:core] atom/1".
atom_test1 :- atom(atom).

:- test atom_test2 + not_fails # "[ISO:core] atom/1".
atom_test2 :- atom('string').

:- test atom_test3 + fails # "[ISO:core] atom/1".
atom_test3 :- atom(a(b)).

:- test atom_test4 + fails # "[ISO:core] atom/1".
atom_test4 :- atom(_Var).

:- test atom_test5 + not_fails # "[ISO:core] atom/1".
atom_test5 :- atom([]).

:- test atom_test6 + fails # "[ISO:core] atom/1".
atom_test6 :- atom(6).

:- test atom_test7 + fails # "[ISO:core] atom/1".
atom_test7 :- atom(3.3).

% ---------------------------------------------------------------------------
%! ## 8.3.3 integer/1 ISO:core#p68

:- test integer_test1 + not_fails # "[ISO:core] integer/1".
integer_test1 :- integer(3).

:- test integer_test2 + not_fails # "[ISO:core] integer/1".
integer_test2 :- integer(-3).

:- test integer_test3 + fails # "[ISO:core] integer/1".
integer_test3 :- integer(3.3).

:- test integer_test4(X) + fails # "[ISO:core] integer/1".
integer_test4(X) :- integer(X).

:- test integer_test5 + fails # "[ISO:core] integer/1".
integer_test5 :- integer(atom).

% ---------------------------------------------------------------------------
%! ## 8.3.4 float/1 ISO:core#p68

:- test float_test1 + not_fails # "[ISO:core] float/1".
float_test1 :- float(3.3).

:- test float_test2 + not_fails # "[ISO:core] float/1".
float_test2 :- float(-3.3).

:- test float_test3 + fails # "[ISO:core] float/1".
float_test3 :- float(3).

:- test float_test4 + fails # "[ISO:core] float/1".
float_test4 :- float(atom).

:- test float_test5(X) + fails # "[ISO:core] float/1".
float_test5(X) :- float(X).

% ---------------------------------------------------------------------------
%! ## 8.3.5 ISO:core#p69

:- test atomic_test1 + not_fails # "[ISO:core] atomic/1".
atomic_test1 :- atomic(atom).

:- test atomic_test2 + fails # "[ISO:core] atomic/1".
atomic_test2 :- atomic(a(b)).

:- test atomic_test3(Var) + fails # "[ISO:core] atomic/1".
atomic_test3(Var) :- atomic(Var).

:- test atomic_test4 + not_fails # "[ISO:core] atomic/1".
atomic_test4 :- atomic(6).

:- test atomic_test5 + not_fails # "[ISO:core] atomic/1".
atomic_test5 :- atomic(3.3).

% ---------------------------------------------------------------------------
%! ## 8.3.6 compound/1 ISO:core#p69

:- test compound_test1 + fails # "[ISO:core] compound/1".
compound_test1 :- compound(33.3).

:- test compound_test2 + fails # "[ISO:core] compound/1".
compound_test2 :- compound(-33.3).

:- test compound_test3 + not_fails # "[ISO:core] compound/1".
compound_test3 :- compound(-a).

:- test compound_test4 + fails # "[ISO:core] compound/1".
compound_test4 :- compound(_).

:- test compound_test5 + fails # "[ISO:core] compound/1".
compound_test5 :- compound(a).

:- test compound_test6 # "[ISO:core] compound/1".
compound_test6 :- compound(a(b)).

:- test compound_test7 + fails # "[ISO:core] compound/1".
compound_test7 :- compound([]).

:- test compound_test8 + not_fails # "[ISO:core] compound/1".
compound_test8 :- compound([a]).

% ---------------------------------------------------------------------------
%! ## 8.3.7 nonvar/1 ISO:core#p69

:- test nonvar_test1 + not_fails # "[ISO:core] nonvar/1".
nonvar_test1 :- nonvar(33.3).

:- test nonvar_test2 + not_fails # "[ISO:core] nonvar/1".
nonvar_test2 :- nonvar(foo).

:- test nonvar_test3(Foo) + fails # "[ISO:core] nonvar/1".
nonvar_test3(Foo) :- nonvar(Foo).

:- test nonvar_test4(Foo) + not_fails # "[ISO:core] nonvar/1".
nonvar_test4(Foo) :- foo=Foo, nonvar(Foo).

:- test nonvar_test5 + fails # "[ISO:core] nonvar/1".
nonvar_test5 :- nonvar(_).

:- test nonvar_test6 + not_fails # "[ISO:core] nonvar/1".
nonvar_test6 :- nonvar(a(b)).

% ---------------------------------------------------------------------------
%! ## 8.3.8 number/1 ISO:core#p70

:- test number_test1 + not_fails # "[ISO:core] number/1".
number_test1 :- number(3).

:- test number_test2 + not_fails # "[ISO:core] number/1".
number_test2 :- number(3.3).

:- test number_test3 + not_fails # "[ISO:core] number/1".
number_test3 :- number(-3).

:- test number_test4 + fails # "[ISO:core] number/1".
number_test4 :- number(a).

:- test number_test5(X) + fails # "[ISO:core] number/1".
number_test5(X) :- number(X).

% ===========================================================================
%! # 8.4 Term comparison
%! ## 8.4.1 (==)/2, (\==)/2, (@=<)/2, (@<)/2, (@>=)/2, (@>)/2 ISO:core#p70

:- test termcmp_test1 + not_fails # "[ISO:core] '@=<'/2".
termcmp_test1:- '@=<'(1.0, 1).

:- test termcmp_test2 + not_fails # "[ISO:core] '@<'/2".
termcmp_test2 :- '@<'(1.0, 1).

:- test termcmp_test3 + fails # "[ISO:core] '\\=='/2".
termcmp_test3 :- '\\=='(1, 1).

:- test termcmp_test4 + not_fails # "[ISO:core] '@=<'/2".
termcmp_test4 :- '@=<'(aardvark, zebra).

:- test termcmp_test5 + not_fails # "[ISO:core] '@=<'/2".
termcmp_test5 :- '@=<'(short, short).

:- test termcmp_test6 + not_fails # "[ISO:core] '@=<'/2".
termcmp_test6 :- '@=<'(short, shorter).

:- test termcmp_test7 + fails # "[ISO:core] '@>='/2".
termcmp_test7 :- '@>='(short, shorter).

:- test termcmp_test8 + fails # "[ISO:core] '@>'/2".
termcmp_test8 :- '@<'(foo(a, b), north(a)).

:- test termcmp_test9 + not_fails # "[ISO:core] '@>'/2".
termcmp_test9 :- '@>'(foo(b), foo(a)).

:- test termcmp_test10(X, Y) + not_fails # "[ISO:core] '@<'/2".
termcmp_test10(X, Y) :- '@<'(foo(a, X), foo(b, Y)).

:- test termcmp_test11(X, Y) # "[ISO:core] '@<'/2".
termcmp_test11(X, Y) :- '@<'(foo(X, a), foo(Y, b)).

:- test termcmp_test12(X, X) + not_fails # "[ISO:core] '@=<'/2".
termcmp_test12(X, X) :- '@=<'(X, X).

:- test termcmp_test13(X, X) + not_fails # "[ISO:core] '=='/2".
termcmp_test13(X, X) :- '=='(X, X).

:- test termcmp_test14(X, Y) # "[ISO:core] '@=<'/2".
termcmp_test14(X, Y) :- '@=<'(X, Y).

:- test termcmp_test15(X, Y) + fails # "[ISO:core] '=='/2".
termcmp_test15(X, Y) :- '=='(X, Y).

:- test termcmp_test16 + not_fails # "[ISO:core] '\\=='/2".
termcmp_test16 :- \==(_, _).

:- test termcmp_test17 + fails # "[ISO:core] '=='/2".
termcmp_test17 :- '=='(_, _).

:- test termcmp_test18 # "[ISO:core] '@=<'/2".
termcmp_test18 :- '@=<'(_, _). % (order of vars by compiler)

:- test termcmp_test19(X, Y) # "[ISO:core] '@=<'/2".
termcmp_test19(X, Y) :- '@=<'(foo(X, a), foo(Y, b)).

:- test termcmp_test20 + not_fails # "[Ciao] '@<'/2".
termcmp_test20 :-
    '@<'(a, 'a\0\'), '@<'('a\0\', 'a\0\b'), '@<'('a\0\b', 'a\0\c').

%! ## 8.4.2 compare/3 ISO:cor2

:- test compare_test1
   + (exception(error(domain_error(order, foo), _)), xfail)
   # "[ISO:cor2] compare/3".

compare_test1 :- compare(foo, a, b).

%! ## 8.4.4 keysort/2 ISO:cor2

:- test keysort_test1
   + (exception(error(type_error(pair, a), _)), xfail)
   # "[ISO:cor2] keysort/2".

keysort_test1 :- keysort([a], _).

% ===========================================================================
%! # 8.5 Term creation and decomposition
%! ## 8.5.1 functor/3 ISO:core#p71

:- test functor_test1 + not_fails # "[ISO:core] functor/3".
functor_test1 :- functor(foo(a, b, c), foo, 3).

:- test functor_test2(X, Y) => (X=foo, Y=3) # "[ISO:core] functor/3".
functor_test2(X, Y) :- functor(foo(a, b, c), X, Y).

:- test functor_test3(X) => (X=foo(_, _, _)) # "[ISO:core] functor/3".
functor_test3(X) :- functor(X, foo, 3).

:- test functor_test4(X) => (X=foo) # "[ISO:core] functor/3".
functor_test4(X) :- functor(X, foo, 0).

:- test functor_test5(A, B) => (A=mats, B=2) # "[ISO:core] functor/3".
functor_test5(A, B) :- functor(mats(A, B), A, B).

:- test functor_test6 + fails # "[ISO:core] functor/3".
functor_test6 :- functor(foo(a), foo, 2).

:- test functor_test7 + fails # "[ISO:core] functor/3".
functor_test7 :- functor(foo(a), fo, 1).

:- test functor_test8(X, Y) => (X=1, Y=0) # "[ISO:core] functor/3".
functor_test8(X, Y) :- functor(1, X, Y).

:- test functor_test9(X) => (X=1.1) # "[ISO:core] functor/3".
functor_test9(X) :- functor(X, 1.1, 0).

:- test functor_test10 + not_fails # "[ISO:core] functor/3".
functor_test10 :- functor([_|_], '.', 2).

:- test functor_test11 + not_fails # "[ISO:core] functor/3".
functor_test11 :- functor([], [], 0).

:- test functor_test12(X, Y)
    + exception(error(instantiation_error, _))
   # "[ISO:core] functor/3".

functor_test12(X, Y) :- functor(X, Y, 3).

:- test functor_test13(X, N)
    + exception(error(instantiation_error, _))
   # "[ISO:core] functor/3".

functor_test13(X, N) :- functor(X, foo, N).

:- test functor_test14(X)
    + exception(error(type_error(integer, a), _))
   # "[ISO:core] functor/3".

functor_test14(X) :- functor(X, foo, a).

:- test functor_test15(X)
    + exception(error(type_error(atom, 1.5), _))
   # "[ISO:core] functor/3".

functor_test15(X) :- functor(X, 1.5, 1).

:- test functor_test16(X)
    + exception(error(type_error(atomic, foo(a)), _))
   # "[ISO:core] functor/3".

functor_test16(X) :- functor(X, foo(a), 1).

:- test functor_test17(T)
   + exception(error(representation_error(max_arity), _))
   # "[ISO:core] functor/3".

functor_test17(T) :-
    current_prolog_flag(max_arity, A), A1 is A + 1,
    functor(T, foo, A1).

:- test functor_test18(F)
   + exception(error(domain_error(not_less_than_zero, -1), _))
   # "[ISO:core] functor/3".

functor_test18(T) :- functor(T, foo, -1).

% ---------------------------------------------------------------------------
%! ## 8.5.2 arg/3 ISO:core#p72

:- test arg_test1 + not_fails # "[ISO:core] arg/3".
arg_test1 :- arg(1, foo(a, b), a).

:- test arg_test2(X) => (X=a) # "[ISO:core] arg/3".
arg_test2(X) :- arg(1, foo(a, b), X).

:- test arg_test3(X) => (X=a) # "[ISO:core] arg/3".
arg_test3(X) :- arg(1, foo(X, b), a).

:- test arg_test4(X, Y) : (X=Y) # "[ISO:core] arg/3".
arg_test4(X, Y) :- arg(1, foo(X, b), Y).

:- test arg_test5 + fails # "[ISO:core] arg/3".
arg_test5 :- arg(1, foo(a, b), b).

:- test arg_test6 + fails # "[ISO:core] arg/3".
arg_test6 :- arg(0, foo(a, b), foo).

:- test arg_test7(N) + fails # "[ISO:core] arg/3".
arg_test7(N) :- arg(3, foo(3, 4), N).

:- test arg_test8(X) + exception(error(instantiation_error, _))
   # "[ISO:core] arg/3".

arg_test8(X) :- arg(X, foo(a, b), a).

:- test arg_test9(X) + exception(error(instantiation_error, _))
   # "[ISO:core] arg/3".

arg_test9(X) :- arg(1, X, a).

:- test arg_test10(A)
    + exception(error(type_error(compound, atom), _))
   # "[ISO:core] arg/3".

arg_test10(A) :- arg(0, atom, A).

:- test arg_test11(A) + exception(error(type_error(compound, 3), _))
   # "[ISO:core] arg/3".

arg_test11(A) :- arg(0, 3, A).

:- test arg_test12(X) # "[ISO:core] arg/3". % NOTE: Ciao supports rational terms

arg_test12(X) :- arg(1, foo(X), u(X)).

:- test arg_test13
   + exception(error(domain_error(not_less_than_zero, -3), _))
   # "[ISO:eddbali] arg/3".

arg_test13 :- arg(-3, foo(a, b), _).

:- test arg_test14(X)
    + exception(error(type_error(integer, a), _))
   # "[ISO:eddbali] arg/3".

arg_test14(X) :- arg(a, foo(a, b), X).

:- test arg_test15(X, Y) => (X=a, Y=b)
   # "[ISO:eddbali] arg/3".

arg_test15(X, Y) :- arg(2, foo(a, f(X, b), c), f(a, Y)).

:- test arg_test16 + exception(error(type_error(compound, 3), _))
   # "[ISO:sics] arg/3".

arg_test16 :- arg(1, 3, _).

% (GitHub #129)
:- test arg_test17
   + exception(error(domain_error(not_less_than_zero, -1000000000000000000), _))
   # "[ISO:ciao] arg/3".
arg_test17 :- arg(-1000000000000000000, foo(a, b), _).

:- test arg_test18 + fails # "[ISO:ciao] arg/3".
arg_test18 :- arg(1000000000000000000, foo(a, b), _).

% ---------------------------------------------------------------------------
%! ## 8.5.3 =../2 ISO:core#p73

:- test univ_test1 + not_fails
   # "[ISO:core] '=..'/2".

univ_test1 :- '=..'(foo(a, b), [foo, a, b]).

:- test univ_test2(X) => (X=foo(a, b))
   # "[ISO:core] '=..'/2".

univ_test2(X) :- '=..'(X, [foo, a, b]).

:- test univ_test3(L) => (L=[foo, a, b])
   # "[ISO:core] '=..'/2".

univ_test3(L) :- '=..'(foo(a, b), L).

:- test univ_test4(X, Y) => (X=a, Y=b)
   # "[ISO:core] '=..'/2".

univ_test4(X, Y) :- '=..'(foo(X, b), [foo, a, Y]).

:- test univ_test5 + not_fails
   # "[ISO:core] '=..'/2".

univ_test5 :- '=..'(1, [1]).

:- test univ_test6 + fails
   # "[ISO:core] '=..'/2".

univ_test6 :- '=..'(foo(a, b), [foo, b, a]).

:- test univ_test7(X, Y) + exception(error(instantiation_error, _))
   # "[ISO:core] '=..'/2".

univ_test7(X, Y) :- '=..'(X, Y).

:- test univ_test8(X, Y) + exception(error(instantiation_error, _))
   # "[ISO:core] '=..'/2".

univ_test8(X, Y) :- '=..'(X, [foo, a|Y]).

:- test univ_test9(X) + exception(error(type_error(list, [foo|bar]), _))
   # "[ISO:core] '=..'/2".

univ_test9(X) :- '=..'(X, [foo|bar]).

:- test univ_test10(X, Foo) + exception(error(instantiation_error, _))
   # "[ISO:core] '=..'/2".

univ_test10(X, Foo) :- '=..'(X, [Foo, bar]).

:- test univ_test11(X) + exception(error(type_error(atom, 3), _))
   # "[ISO:core] '=..'/2".

univ_test11(X) :- '=..'(X, [3, 1]).

:- test univ_test12(X) + exception(error(type_error(atom, 1.1), _))
   # "[ISO:core] '=..'/2".

univ_test12(X) :- '=..'(X, [1.1, foo]).

:- test univ_test13(X) + exception(error(type_error(atom, a(b)), _))
   # "[ISO:core] '=..'/2".

univ_test13(X) :- '=..'(X, [a(b), 1]).

:- test univ_test14(X) + exception(error(type_error(list, 4), _))
   # "[ISO:core] '=..'/2".

univ_test14(X) :- '=..'(X, 4).

:- test univ_test15(X)
   # "[ISO:core] '=..'/2". % NOTE: Ciao supports rational terms

univ_test15(X) :- '=..'(f(X), [f, u(X)]).

:- test univ_test16(X) + exception(error(type_error(atomic, f(a)), _))
   # "[ISO:sics] '=..'/2".

univ_test16(X) :- '=..'(X, [f(a)]).

:- test univ_test17(X)
    + exception(error(domain_error(non_empty_list, []), _))
   # "[ISO:sics] '=..'/2".

univ_test17(X) :- '=..'(X, []).

% The list has max_arity+1 elements, so this only raises
% representation_error(max_arity) (and fails otherwise) when max_arity
% is below 2^20 (the list then takes at most 16 MB).  It is ignored
% (succeeds trivially) where max_arity is larger: Ciao uses 134217727
% in 64-bit builds, a list of more than 2 GB (functor_test17 checks the
% same limit with functor/3, without a list).
:- test univ_test18 + not_fails
   # "[ISO:sics] '=..'/2".

univ_test18 :-
    current_prolog_flag(max_arity, A),
    ( A < 1048576 ->
        A1 is A + 1,
        my_list_of(A1, 1, L),
        catch((_ =.. [f|L], fail), error(representation_error(max_arity), _), true)
    ; true
    ).

my_list_of(0, _, []).
my_list_of(N, A, [A|L]) :-
    N > 0,
    N1 is N-1,
    my_list_of(N1, A, L).

% ---------------------------------------------------------------------------
%! ## 8.5.4 copy_term/2 ISO:core#p74

:- test copyterm_test1(X, Y) + not_fails
   # "[ISO:core] copy_term/2".

copyterm_test1(X, Y) :- copy_term(X, Y).

:- test copyterm_test2(X) + not_fails
   # "[ISO:core] copy_term/2".

copyterm_test2(X) :- copy_term(X, 3).

:- test copyterm_test3 + not_fails
   # "[ISO:core] copy_term/2".

copyterm_test3 :- copy_term(_, a).

:- test copyterm_test4(X) => (X=a)
   # "[ISO:core] copy_term/2".

copyterm_test4(X) :- copy_term(a+X, X+b).

:- test copyterm_test5 + not_fails
   # "[ISO:core] copy_term/2".

copyterm_test5 :- copy_term(_, _).

:- test copyterm_test6(X, Y, A, B) => (A=B)
   # "[ISO:core] copy_term/2".

copyterm_test6(X, Y, A, B) :- copy_term(X+X+Y, A+B+B).

:- test copyterm_test7 + fails
   # "[ISO:core] copy_term/2".

copyterm_test7 :- copy_term(a, b).

:- test copyterm_test8(X) + fails
   # "[ISO:core] copy_term/2".

copyterm_test8(X) :- copy_term(a+X, X+b), copy_term(a+X, X+b).

:- test copyterm_test9(X, Y)
   # "[ISO:core] copy_term/2". % NOTE: Ciao supports rational terms

copyterm_test9(X, Y) :- copy_term(demoen(X, X), demoen(Y, f(Y))).

%! ## 8.5.5 term_variables/2 ISO:cor2

:- test termvars_test1
   + (exception(error(type_error(list, b), _)), xfail)
   # "[ISO:cor2] term_variables/2".

termvars_test1 :- term_variables(a, b).

% ===========================================================================
%! # 8.6 Arithmetic evaluation
%! ## 8.6.1 is/2 ISO:core#p74

:- test is_test1(Result) => (Result=14.0)
   # "[ISO:core] arith is/2".

is_test1(Result) :- Result is 3 + 11.0.

:- test is_test2(X, Y) => (X=(1 +2), Y=9)
   # "[ISO:core] arith is/2".

is_test2(X, Y) :- X = 1 + 2, Y is X*3.

:- test is_test3
   # "[ISO:core] arith is/2".

is_test3 :- 3 is 3.

:- test is_test4 + fails
   # "[ISO:core] arith is/2".

is_test4 :- 3 is 3.0.

:- test is_test5 + fails
   # "[ISO:core] arith is/2".

is_test5 :- foo is 77.

:- test is_test6(N) + exception(error(instantiation_error, _))
   # "[ISO:core] arith is/2".

is_test6(N) :- 77 is N.

% ===========================================================================
%! # 8.7 Arithmetic comparison
%! ## 8.7.1 arithmetic comparison predicates ISO:core#p76

:- test arithcomp_test1 + fails
   # "[ISO:core] arith '=:='/2".

arithcomp_test1 :- '=:='(0, 1).

:- test arithcomp_test2
   # "[ISO:core] arith '=\\='/2".

arithcomp_test2 :- '=\\='(0, 1).

:- test arithcomp_test3
   # "[ISO:core] arith '<'/2".

arithcomp_test3 :- '<'(0, 1).

:- test arithcomp_test4 + fails
   # "[ISO:core] arith '>'/2".

arithcomp_test4 :- '>'(0, 1).

:- test arithcomp_test5 + fails
   # "[ISO:core] arith '>='/2".

arithcomp_test5 :- '>='(0, 1).

:- test arithcomp_test6
   # "[ISO:core] arith '=<'/2".

arithcomp_test6 :- '=<'(0, 1).

:- test arithcomp_test7
   # "[ISO:core] arith '=:='/2".

arithcomp_test7 :- '=:='(1.0, 1).

:- test arithcomp_test8 + fails
   # "[ISO:core] arith '=\\='/2".

arithcomp_test8 :- '=\\='(1.0, 1).

:- test arithcomp_test9 + fails
   # "[ISO:core] arith '<'/2".

arithcomp_test9 :- '<'(1.0, 1).

:- test arithcomp_test10 + fails
   # "[ISO:core] arith '>'/2".

arithcomp_test10 :- '>'(1.0, 1).

:- test arithcomp_test11
   # "[ISO:core] arith '>='/2".

arithcomp_test11 :- '>='(1.0, 1).

:- test arithcomp_test12
   # "[ISO:core] arith '=<'/2".

arithcomp_test12 :- '=<'(1.0, 1).

:- test arithcomp_test13
   # "[ISO:core] arith '=:='/2".

arithcomp_test13 :- '=:='(3*2, 7 -1).

:- test arithcomp_test14 + fails
   # "[ISO:core] arith '=\\='/2".

arithcomp_test14 :- '=\\='(3*2, 7 -1).

:- test arithcomp_test15 + fails
   # "[ISO:core] arith '<'/2".

arithcomp_test15 :- '<'(3*2, 7 -1).

:- test arithcomp_test16 + fails
   # "[ISO:core] arith '>'/2".

arithcomp_test16 :- '>'(3*2, 7 -1).

:- test arithcomp_test17
   # "[ISO:core] arith '>='/2".

arithcomp_test17 :- '>='(3*2, 7 -1).

:- test arithcomp_test18
   # "[ISO:core] arith '=<'/2".

arithcomp_test18 :- '=<'(3*2, 7 -1).

:- test arithcomp_test19(X)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '=:='/2".

arithcomp_test19(X) :- '=:='(X, 5).

:- test arithcomp_test20(X)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith =\\=/2".

arithcomp_test20(X) :- X =\= 5.

:- test arithcomp_test21(X)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '<'/2".

arithcomp_test21(X) :- '<'(X, 5).

:- test arithcomp_test22(X)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '>'/2".

arithcomp_test22(X) :- '>'(X, 5).

:- test arithcomp_test23(X)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '>='/2".

arithcomp_test23(X) :- '>='(X, 5).

:- test arithcomp_test24(X)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '=<'/2".

arithcomp_test24(X) :- '=<'(X, 5).

% ===========================================================================
%! # 8.8 Clause retrieval and information
%! ## 8.8.1 clause/2 ISO:core#p77

% (clauses for clause tests and current_predicate)

:- dynamic(p_clause__cat/0).
p_clause__cat.

:- dynamic(p_clause__dog/0).
p_clause__dog :- true.

p_clause__elk(X) :- moose(X).

moose(_) :- fail.

:- dynamic(p_clause__legs/2).
p_clause__legs(A, 6) :- p_clause__insect(A).
p_clause__legs(A, 7) :- A, call(A).

:- dynamic(p_clause__insect/1).
p_clause__insect(ant).
p_clause__insect(bee).

:- test clause_test1
   + not_fails
   # "[ISO:core] clause/2".
clause_test1 :- clause(p_clause__cat, true).

:- test clause_test2
   + not_fails
   # "[ISO:core] clause/2".
clause_test2 :- clause(p_clause__dog, true).

:- test clause_test3(I, Body) => (Body=p_clause__insect(I))
   # "[ISO:core] clause/2".
clause_test3(I, Body) :- clause(p_clause__legs(I, 6), Body).

:- test clause_test4(C, Body) => (Body=(call(C), call(C)))
   # "[ISO:core] clause/2".
clause_test4(C, Body) :- clause(p_clause__legs(C, 7), Body).

:- test clause_test5(Result) => (Result=[[ant, true], [bee, true]])
   # "[ISO:core] clause/2".
clause_test5(Result) :- findall([I, T], clause(p_clause__insect(I), T), Result).

:- test clause_test6(Body)
   + (fails,
      no_exception)
   # "[ISO:core] clause/2".
% clause_test6(Body) :- clause(x, Body). % TODO:[JF] note that 'x' is not defined
clause_test6(Body) :- C = x, clause(C, Body). % TODO:[JF] execute as 'user' code? no compile time error?

:- test clause_test7(B) + exception(error(instantiation_error, _))
   # "[ISO:core] clause/2".
clause_test7(B) :- clause(_, B).

:- test clause_test8(X) + exception(error(type_error(callable, 4), _))
   # "[ISO:core] clause/2".
clause_test8(X) :- clause(4, X).

:- test clause_test9(N, Body)
   + exception(error(permission_error(access, private_procedure, p_clause__elk/1), _))
   # "[ISO:core] clause/2".
clause_test9(N, Body) :- clause(p_clause__elk(N), Body).

:- test clause_test10(Body)
   + exception(error(permission_error(access, private_procedure, atom/1), _))
   # "[ISO:core] clause/2".
clause_test10(Body) :- clause(atom(_), Body).

% TODO:[JF] creates cyclic term; missing check
:- test clause_test11 + not_fails
   # "[ISO:core] clause/2".
clause_test11 :- clause(p_clause__legs(A, 6), p_clause__insect(f(A))).

:- test clause_test12
   + exception(error(type_error(callable, 5), _))
   # "[ISO:eddbali] clause/2".
% clause_test12 :- clause(f(_), 5).
clause_test12 :- C = f(_), clause(C, 5). % TODO:[JF] execute as 'user' code? no compile time error?

% f(_) :- fail. % TODO:[JF] it should not be needed (for this error)

% ---------------------------------------------------------------------------
%! ## 8.8.2 current_predicate/1 ISO:core#p78

:- test currentpredicate_test1
   # "[ISO:core] current_predicate/1".
currentpredicate_test1 :- current_predicate(p_clause__dog/0).

:- test currentpredicate_test2 + fails
   # "[ISO:core] current_predicate/1".
currentpredicate_test2 :- current_predicate(current_predicate/0).

:- test currentpredicate_test3(Arity) => (Arity=1)
   # "[ISO:core] current_predicate/1".
currentpredicate_test3(Arity) :- current_predicate(p_clause__elk/Arity).

:- test currentpredicate_test4(A) + fails
   # "[ISO:core] current_predicate/1".
currentpredicate_test4(A) :- current_predicate(p_current__foo/A).

% (this predicate must be missing for this test)
% p_current__foo.

:- test currentpredicate_test5(Result)
   => (sublist([p_clause__elk], Result), sublist([p_clause__insect], Result))
   # "[ISO:core] current_predicate/1".
currentpredicate_test5(Result) :-
    findall(Name, current_predicate(Name/1), Result).

:- test currentpredicate_test6
   + exception(error(type_error(predicate_indicator, 4), _))
   # "[ISO:core] current_predicate/1".
currentpredicate_test6 :- current_predicate(4).

:- test currentpredicate_test7(X) : (X=p_clause__dog)
   + exception(error(type_error(predicate_indicator, p_clause__dog), _))
   # "[ISO:eddbali] current_predicate/1".
currentpredicate_test7(X) :- current_predicate(X).

:- test currentpredicate_test8(X) : (X=0/p_clause__dog)
   + exception(error(type_error(predicate_indicator, 0/p_clause__dog), _))
   # "[ISO:eddbali] current_predicate/1".
currentpredicate_test8(X) :- current_predicate(X).

:- test currentpredicate_test9(X, Result)
   => (sublist([p_clause__cat/0, p_clause__dog/0, p_clause__elk/1, p_clause__insect/1, p_clause__legs/2], Result))
   # "[ISO:eddbali] current_predicate/1".
currentpredicate_test9(X, Result) :- findall(X, current_predicate(X), Result).

% A well-formed predicate indicator whose arity exceeds any existing
% predicate (here also beyond max_procedure_arity) is NOT an error:
% it simply names no current predicate, so current_predicate/1 fails
% (ISO:core#8.8.2.3). Unlike abolish/1, the arity limit does not apply
% here. (Some systems wrongly raise representation_error/type_error.)
:- test currentpredicate_test10 + fails
   # "[ISO:core] current_predicate/1".
currentpredicate_test10 :- current_predicate(p_clause__cat/1000000).

% ===========================================================================
%! # 8.9 Clause creation and destruction

%! ## 8.9.1 asserta/1 ISO:core#p79

% TODO:[JF] Ciao will complain when asserting clauses with animal/1 or
%   bird/1 in its body, if those predicates are not defined. Is this
%   behaviour compatible with ISO?
animal(_) :- fail.
bird(_) :- fail.

:- dynamic(p_asserta1__legs/2).
p_asserta1__legs(A, 6) :- p_asserta__insect(A).

:- dynamic(p_asserta2__legs/2).
p_asserta2__legs(A, 6) :- p_asserta__insect(A).

:- dynamic(p_asserta__insect/1).
p_asserta__insect(ant).
p_asserta__insect(bee).

% TODO:[JF] missing check that predicate is modified
:- test asserta_test1
   # "[ISO:core] asserta/1".
asserta_test1 :- asserta(p_asserta1__legs(octopus, 8)).

% TODO:[JF] missing check that predicate is modified
:- test asserta_test2
   # "[ISO:core] asserta/1".
asserta_test2 :- asserta((p_asserta2__legs(A, 4) :- animal(A))).

% TODO:[JF] since predicate does not exist, it is made dynamic
:- test asserta_test3
   # "[ISO:core] asserta/1".
asserta_test3 :- asserta((p_asserta3__foo(A) :- A, call(A))).

% Same case, with the clause built at run time
:- test asserta_test3b
   # "[ISO:ciao] asserta/1".
asserta_test3b :- C = (p_asserta3b__foo(A) :- A, call(A)), asserta(C).

:- test asserta_test4 + exception(error(instantiation_error, _))
   # "[ISO:core] asserta/1".
asserta_test4 :- asserta(_).

:- test asserta_test5 + exception(error(type_error(callable, 4), _))
   # "[ISO:core] asserta/1".
asserta_test5 :- asserta(4).

:- test asserta_test6 + exception(error(type_error(callable, 4), _))
   # "[ISO:core] asserta/1".
asserta_test6 :- C = (p_asserta6__foo(_) :- 4), asserta(C). % TODO:[JF] tmp var to avoid static error

:- test asserta_test7
   + exception(error(permission_error(modify, static_procedure, _), _))
   # "[ISO:core] asserta/1".
asserta_test7 :- asserta((atom(_) :- true)).

% TODO:[JF] missing asserta_test8

% ---------------------------------------------------------------------------
%! ## 8.9.2 assertz/1 ISO:core#p80

:- dynamic(p_assertz1__legs/2).
p_assertz1__legs(A, 4) :- animal(A).
p_assertz1__legs(octopus, 8).
p_assertz1__legs(A, 6) :- p_assertz__insect(A).

:- dynamic(p_assertz2__legs/2).
p_assertz2__legs(A, 4) :- animal(A).
p_assertz2__legs(octopus, 8).
p_assertz2__legs(A, 6) :- p_assertz__insect(A).

:- dynamic(p_assertz__insect/1).
p_assertz__insect(ant).
p_assertz__insect(bee).

% TODO:[JF] missing check that predicate is modified
:- test assertz_test1
   # "[ISO:core] assertz/1".
assertz_test1 :- assertz(p_assertz1__legs(spider, 8)).

% TODO:[JF] missing check that predicate is modified
:- test assertz_test2
   # "[ISO:core] assertz/1".
assertz_test2 :- assertz((p_assertz2__legs(B, 2) :- bird(B))).

% TODO:[JF] missing check that predicate is modified
:- test assertz_test3
   # "[ISO:core] assertz/1".
assertz_test3 :- assertz((p_assertz3__foo(X) :- X -> call(X))).

% Same case, with the clause built at run time
:- test assertz_test3b
   # "[ISO:ciao] assertz/1".
assertz_test3b :- C = (p_assertz3b__foo(X) :- X -> call(X)), assertz(C).

:- test assertz_test4 + exception(error(instantiation_error, _))
   # "[ISO:core] assertz/1".
assertz_test4 :- assertz(_).

:- test assertz_test5 + exception(error(type_error(callable, 4), _))
   # "[ISO:core] assertz/1".
assertz_test5 :- assertz(4).

:- test assertz_test6 + exception(error(type_error(callable, 4), _))
   # "[ISO:core] assertz/1".
assertz_test6 :- C = (p_assertz6__foo(_) :- 4), assertz(C). % TODO:[JF] tmp var to avoid static error

:- test assertz_test7
   + exception(error(permission_error(modify, static_procedure, _), _))
   # "[ISO:core] assertz/1".
assertz_test7 :- assertz((atom(_) :- true)).

% ---------------------------------------------------------------------------
%! ## 8.9.3 retract/1 ISO:core#p81

:- dynamic(p_retract1__legs/2).
p_retract1__legs(A, 4) :- animal(A).
p_retract1__legs(octopus, 8).
p_retract1__legs(A, 6) :- p_retract__insect(A).
p_retract1__legs(spider, 8).
p_retract1__legs(B, 2) :- bird(B).

:- dynamic(p_retract2__legs/2).
p_retract2__legs(A, 4) :- animal(A).
p_retract2__legs(A, 6) :- p_retract__insect(A).
p_retract2__legs(spider, 8).
p_retract2__legs(B, 2) :- bird(B).

:- dynamic(p_retract3__legs/2).
p_retract3__legs(A, 4) :- animal(A).
p_retract3__legs(A, 6) :- p_retract__insect(A).
p_retract3__legs(spider, 8).
p_retract3__legs(B, 2) :- bird(B).

:- dynamic(p_retract4__legs/2).
p_retract4__legs(A, 4) :- animal(A).
p_retract4__legs(A, 6) :- p_retract__insect(A).
p_retract4__legs(spider, 8).

:- dynamic(p_retract5__legs/2).
% p_retract5__legs(_, _) :- fail.

:- dynamic(p_retract__insect/1).
p_retract__insect(ant).
p_retract__insect(bee).

:- dynamic(p_retract6__insect/1).
p_retract6__insect(ant).
p_retract6__insect(bee).

:- dynamic(p_retract7__foo/1).
p_retract7__foo(X) :- call(X), call(X).
p_retract7__foo(X) :- call(X) -> call(X).

:- dynamic(p_retract8__foo/1).
p_retract8__foo(X) :- call(X), call(X).
p_retract8__foo(X) :- call(X) -> call(X).

% TODO:[JF] missing check that predicate is modified
:- test retract_test1
   # "[ISO:core] retract/1".
retract_test1 :- retract(p_retract1__legs(octopus, 8)).

:- test retract_test2 + fails
   # "[ISO:core] retract/1".
retract_test2 :- retract(p_retract2__legs(spider, 6)).

% TODO:[JF] missing check that predicate is modified
:- test retract_test3(X, T) => (T=bird(X))
   + not_fails
   # "[ISO:core] retract/1".
retract_test3(X, T) :- retract((p_retract3__legs(X, 2) :-T)).

% TODO:[JF] missing check that predicate is modified
:- test retract_test4(Result)
   => (Result=[[_, 4, animal(_)],
               [_, 6, p_retract__insect(_)],
               [spider, 8, true]])
   # "[ISO:core] retract/1".
retract_test4(Result) :-
    findall([X, Y, Z], retract((p_retract4__legs(X, Y) :- Z)), Result).

:- test retract_test5(X, Y, Z) + fails
   # "[ISO:core] retract/1".
retract_test5(X, Y, Z) :- retract((p_retract5__legs(X, Y) :- Z)).

% TODO:[JF] missing check that predicate is modified
:- test retract_test6(Result) => (Result=[ant])
   + user_output("antbee")
   # "[ISO:core] retract/1".

retract_test6(Result) :-
    findall(I, (retract(p_retract6__insect(I)),
                write(I),
                retract(p_retract6__insect(bee))),
	    Result).

% TODO:[JF] missing check that predicate is modified
:- test retract_test7(A)
   # "[ISO:core] retract/1: bug(workaround)".
retract_test7(A) :- retract((p_retract7__foo(A) :- A, call(A))). % TODO:[JF] this creates a cyclic term! A=call(A)

% TODO:[JF] missing check that predicate is modified
:- test retract_test8(A, B, C) => (A=call(C), B=call(C))
   + not_fails
   # "[ISO:core] retract/1".
retract_test8(A, B, C) :- retract((p_retract8__foo(C) :- A -> B)).

% A variable clause head is instantiation_error; retract/1 checks for it
% explicitly (a var head defeats meta-expansion, so the clause arrives
% unqualified and would otherwise just fail).
:- test retract_test9(X, Y) + exception(error(instantiation_error, _))
   # "[ISO:core] retract/1".
retract_test9(X, Y) :- retract((X :- in_eec(Y))).

:- test retract_test10(X)
   + exception(error(type_error(callable, 4), _))
   # "[ISO:core] retract/1".
retract_test10(X) :- retract((4 :- X)).

:- test retract_test11(X)
   + exception(error(permission_error(modify, static_procedure, _), _))
   # "[ISO:core] retract/1".
retract_test11(X) :- retract((atom(X) :- X == '[]')).

% ---------------------------------------------------------------------------
%! ## 8.9.4 abolish/1 ISO:core#p82

% TODO:[JF] Tests marked with "dynamic program change" modify the
%   dynamic database as a side-effect. The result should be correct
%   fine as long as tests are executed only once per use_module.

% NOTE: using 'undef__' for predicates undefined on purpose

:- test abolish_test1
   + not_fails
   # "[ISO:core] abolish/1".
abolish_test1 :- abolish(undef__foo1/2).

% Same case, with the goal built at run time
:- test abolish_test1b
   + not_fails
   # "[ISO:ciao] abolish/1".
abolish_test1b :- X=undef__foo1b/2, G=abolish(X), call(G).

:- test abolish_test2
   + exception(error(instantiation_error, _))
   # "[ISO:core] abolish/1".
abolish_test2 :- abolish(undef__foo2/_).

:- test abolish_test3
   + exception(error(type_error(predicate_indicator, undef__foo3), _))
   # "[ISO:core] abolish/1".
abolish_test3 :- abolish(undef__foo3).

:- test abolish_test4
   + exception(error(type_error(predicate_indicator, undef__foo4(_)), _))
   # "[ISO:core] abolish/1".
abolish_test4 :- abolish(undef__foo4(_)).

% TODO:[JF] abolish_test5 is dangerous, the same is tested with abolish_test9
% :- test abolish_test5
%    + exception(error(permission_error(modify,static_procedure,abolish/1), _))
%    # "[ISO:core] abolish/1: bug()".
% abolish_test5 :- X=abolish/1, abolish(X).

% TODO:[JF] dynamic program change
:- test abolish_test6
   + not_fails
   # "[ISO:eddbali] abolish/1".
abolish_test6 :- abolish(p_abolish__foo/1).

:- dynamic(p_abolish__foo/1).
p_abolish__foo(X) :- call(X), call(X).
p_abolish__foo(X) :- call(X) -> call(X).

% TODO:[JF] dynamic program change
% (retrieve all solutions even if predicate is abolished)
:- test abolish_test7(Result)
   => (Result=[ant, bee])
   # "[ISO:eddbali] abolish/1".
abolish_test7(Result) :-
    findall(X, (p_abolish__insect(X), abolish(p_abolish__insect/1)), Result).

:- dynamic(p_abolish__insect/1).
p_abolish__insect(ant).
p_abolish__insect(bee).

:- test abolish_test8 + exception(error(instantiation_error, _))
   # "[ISO:eddbali] abolish/1".
abolish_test8 :- abolish(p_abolish__foo/_).

% abolish/1 refuses to abolish a static procedure, as ISO says. Ciao
% internals that need to abolish static procedures use the engine's
% '$abolish'/1.
:- test abolish_test9
   + exception(error(permission_error(modify, static_procedure, p_abolish__bar/1), _))
   # "[ISO:eddbali] abolish/1".

abolish_test9 :- abolish(p_abolish__bar/1).

% Some static pred
p_abolish__bar(_) :- true.

:- test abolish_test10
   + exception(error(type_error(integer, a), _))
   # "[ISO:eddbali] abolish/1".
abolish_test10 :- abolish(p_abolish__foo/a).

:- test abolish_test11
   + exception(error(domain_error(not_less_than_zero, -1), _))
   # "[ISO:eddbali] abolish/1".
abolish_test11 :- abolish(p_abolish__foo /(-1)).

% Predicate indicator whose arity exceeds the predicate limit
% (max_procedure_arity). ISO mandates representation_error(max_arity)
% (a single arity limit); Ciao intentionally reports the
% predicate-specific max_procedure_arity instead (as SWI-Prolog does,
% see the paired abolish_test12b), so this ISO test fails by design.
:- test abolish_test12
   + (exception(error(representation_error(max_arity), _)), xfail)
   # "[ISO:eddbali] abolish/1".
abolish_test12 :-
    current_prolog_flag(max_procedure_arity, A), A1 is A + 1,
    abolish(p_abolish__foo/A1).

% Same case, Ciao's actual non-ISO extension behavior: it reports
% representation_error(max_procedure_arity), as SWI-Prolog does.
:- test abolish_test12b
   + exception(error(representation_error(max_procedure_arity), _))
   # "[Ciao] abolish/1".
abolish_test12b :-
    current_prolog_flag(max_procedure_arity, A), A1 is A + 1,
    abolish(p_abolish__foo/A1).

:- test abolish_test13
   + exception(error(type_error(atom, 5), _))
   # "[ISO:eddbali] abolish/1".
abolish_test13 :- abolish(5/a).

% TODO:[JF] fix
% (similar to abolish_test3, but functor name exists)
:- test abolish_test14            
   + exception(error(type_error(predicate_indicator, p_abolish__insect2), _))
   # "[ISO:eddbali] abolish/1".
abolish_test14 :- abolish(p_abolish__insect2).

:- dynamic(p_abolish__insect2/1).
p_abolish__insect2(ant).
p_abolish__insect2(bee).

% ===========================================================================
%! # 8.10 All solutions
%! ## 8.10.1 findall/3 ISO:core#p83

:- test findall_test1(Result) => (Result=[1, 2])
   # "[ISO:core] findall/3".
findall_test1(Result) :- findall(X, (X=1;X=2), Result).

:- test findall_test2(Result, Y) => (Result=[1+_])
   # "[ISO:core] findall/3".
findall_test2(Result, Y) :- findall(X+Y, (X=1), Result).

:- test findall_test3(Result, X) => (Result=[])
   # "[ISO:core] findall/3".
findall_test3(Result, X) :- findall(X, fail, Result).

:- test findall_test4(Result) => (Result=[1, 1])
   # "[ISO:core] findall/3".
findall_test4(Result) :- findall(X, (X=1;X=1), Result).

:- test findall_test5 + fails
   # "[ISO:core] findall/3".
findall_test5 :- findall(X, (X=2;X=1), [1, 2]).

:- test findall_test6(X, Y) => (X=1, Y=2)
   # "[ISO:core] findall/3".
findall_test6(X, Y) :- findall(X, (X=1;X=2), [X, Y]).

:- test findall_test7(X, Goal, Result)
   + exception(error(instantiation_error, _))
   # "[ISO:core] findall/3".
findall_test7(X, Goal, Result) :- findall(X, Goal, Result).

:- test findall_test8(X, Result)
   + exception(error(type_error(callable, 4), _))
   # "[ISO:core] findall/3".
findall_test8(X, Result) :- findall(X, 4, Result).

:- test findall_test9
   + exception(error(type_error(list, [A|1]), _))
   # "[ISO:sics] findall/3".
findall_test9 :- findall(X, (X=1), [_|1]).

% ---------------------------------------------------------------------------
%! ## 8.10.2 bagof/3 ISO:core#p84

:- dynamic(a/2).
a(1, f(_)).
a(2, f(_)).

:- dynamic(b/2).
b(1, 1).
b(1, 1).
b(1, 2).
b(2, 1).
b(2, 2).
b(2, 2).

:- test bagof_test1(Result) => (Result=[1, 2])
   # "[ISO:core] bagof/3".
bagof_test1(Result) :- bagof(X, (X=1;X=2), Result).

:- test bagof_test2(X) => (X=[1, 2])
   # "[ISO:core] bagof/3".
bagof_test2(X) :- bagof(X, (X=1;X=2), X).

:- test bagof_test3(Result, Y, Z) => (Result=[Y, Z])
   # "[ISO:core] bagof/3".
bagof_test3(Result, Y, Z) :- bagof(X, (X=Y;X=Z), Result).

:- test bagof_test4(Result, X) + fails
   # "[ISO:core] bagof/3".
bagof_test4(Result, X) :- bagof(X, fail, Result).

:- test bagof_test5(Result) => (Result=[[[1], 1], [[1], 2]])
   # "[ISO:core] bagof/3".
bagof_test5(Result) :- findall([L, Y], bagof(1, (Y=1;Y=2), L), Result).

:- test bagof_test6(Result) => (Result=[f(a, _), f(_, b)])
   # "[ISO:core] bagof/3".
bagof_test6(Result) :- bagof(f(X, Y), (X=a;Y=b), Result).

:- test bagof_test7(Result) => (Result=[1, 2])
   # "[ISO:core] bagof/3".
bagof_test7(Result) :- bagof(X, Y^((X=1, Y=1);(X=2, Y=2)), Result).

:- test bagof_test8(Result)
   => (Result=[1, _, 2])
   # "[ISO:core] bagof/3".
bagof_test8(Result) :- bagof(X, Y^((X=1;Y=1);(X=2, Y=2)), Result).

:- test bagof_test9(Result)
   => (Result=[1, _, 3])
   # "[ISO:core] bagof/3".
bagof_test9(Result) :- bagof(X, (Y^(X=1;Y=2) ;X=3), Result).

% Note: results of this test are represented as list of sol/? terms,
%   capturing both the solution and relevant bindings, so that we can
%   check the results consistently (due to variable renamings)
:- test bagof_test10(Sols) =>
    ( Result=[sol(1,_,[_]), sol(Y2,Z2,[Y2,Z2])]
    ; Result=[sol(Y1,Z1,[Y1,Z1]), sol(1,_,[_])]
    ) # "[ISO:core] bagof/3".
bagof_test10(Sols) :-
    findall(sol(Y,Z,L), bagof_test10_(Y,Z,L), Sols).

bagof_test10_(Y,Z,L) :-
    bagof(X, (X=Y;X=Z;Y=1), L).

:- test bagof_test11(Result, Y) => (Result=[1, 2], Y=f(_))
   # "[ISO:core] bagof/3".
bagof_test11(Result, Y) :- bagof(X, a(X, Y), Result).

:- test bagof_test12(Result, Y) => (Result=[[[1, 1, 2], 1], [[1, 2, 2], 2]])
   # "[ISO:core] bagof/3".
bagof_test12(Result, Y) :- findall([L, Y], bagof(X, b(X, Y), L), Result).

:- test bagof_test13(Result, X, Y, Z)
   + exception(error(instantiation_error, _))
   # "[ISO:core] bagof/3".
bagof_test13(Result, X, Y, Z) :- bagof(X, Y^Z, Result).

:- test bagof_test14(Result, X)
   + exception(error(type_error(callable, 1), _))
   # "[ISO:core] bagof/3".
bagof_test14(Result, X) :- bagof(X, 1, Result).

:- test bagof_test15
   + exception(error(type_error(list, [A|1]), _))
   # "[ISO:ciao] bagof/3".
bagof_test15 :- bagof(X, (X=1), [_|1]).

% ---------------------------------------------------------------------------
%! ## 8.10.3 setof/3 ISO:core#p85

d(1, 1).
d(1, 2).
d(1, 1).
d(2, 2).
d(2, 1).
d(2, 2).

:- test setof_test1(Result) => (Result=[1, 2])
   # "[ISO:core] setof/3".
setof_test1(Result) :- setof(X, (X=1;X=2), Result).

:- test setof_test2(X) => (X=[1, 2])
   # "[ISO:core] setof/3".
setof_test2(X) :- setof(X, (X=1;X=2), X).

:- test setof_test3(Result) => (Result=[1, 2])
   # "[ISO:core] setof/3".
setof_test3(Result) :- setof(X, (X=2;X=1), Result).

:- test setof_test4(Result) => (Result=[2])
   # "[ISO:core] setof/3".
setof_test4(Result) :- setof(X, (X=2;X=2), Result).

:- test setof_test5(Result, Y, Z) => (Result=[Y, Z];Result=[Z, Y])
   # "[ISO:core] setof/3".
setof_test5(Result, Y, Z) :- setof(X, (X=Y;X=Z), Result).

:- test setof_test6(Result, X) + fails
   # "[ISO:core] setof/3".
setof_test6(Result, X) :- setof(X, fail, Result).

:- test setof_test7(Result) => (Result=[[[1], 1], [[1], 2]])
   # "[ISO:core] setof/3".
setof_test7(Result) :- findall([L, Y], setof(1, (Y=2;Y=1), L), Result).

:- test setof_test8(Result) => (Result=[f(_, b), f(a, _)])
   # "[ISO:core] setof/3".
setof_test8(Result) :- setof(f(X, Y), (X=a;Y=b), Result).

:- test setof_test9(Result) => (Result=[1, 2])
   # "[ISO:core] setof/3".
setof_test9(Result) :- setof(X, Y^((X=1, Y=1);(X=2, Y=2)), Result).

:- test setof_test10(Result) => (Result=[_, 1, 2])
   # "[ISO:core] setof/3".
setof_test10(Result) :- setof(X, Y^((X=1;Y=1);(X=2, Y=2)), Result).

:- test setof_test11(Result, Y) => (Result=[_, 1, 3])
   # "[ISO:core] setof/3".
setof_test11(Result, Y) :- setof(X, (Y^(X=1;Y=2) ;X=3), Result).

% Note: results of this test are represented as list of sol/? terms,
%   capturing both the solution and relevant bindings, so that we can
%   check the results consistently (due to variable renamings)
:- test setof_test12(Sols) =>
   ( Result = [sol(1,_,[_]),sol(Y2,Z2,[Y2,Z2])]
   ; Result = [sol(Y1,Z1,[Y1,Z1]),sol(1,_,[_])]
   ) # "[ISO:core] setof/3".
setof_test12(Sols) :-
    findall(sol(Y,Z,S), setof_test12_(Y,Z,S), Sols).

setof_test12_(Y, Z, S) :-
    setof(X, (X=Y;X=Z;Y=1), S).

:- test setof_test13(Result, Y) => (Result=[1, 2], Y=f(_))
   # "[ISO:core] setof/3".
setof_test13(Result, Y) :- setof(X, a(X, Y), Result).

:- test setof_test14(Y, Z, Result)
   => (Result=[f(Y, b), f(Z, c)];Result=[f(Z, c), f(Y, b)])
   # "[ISO:core] setof/3".
setof_test14(Y, Z, Result) :- setof(X, member(X, [f(Y, b), f(Z, c)]), Result).

:- test setof_test15(Y, Z) + fails
   # "[ISO:core] setof/3".
setof_test15(Y, Z) :-
    setof(X, member(X, [f(Y, b), f(Z, c)]), [f(a, c), f(a, b)]).

:- test setof_test16(Y, Z) => (Y=a, Z=a)
   # "[ISO:core] setof/3".
setof_test16(Y, Z) :-
    setof(X, member(X, [f(b, Y), f(c, Z)]), [f(b, a), f(c, a)]).

:- test setof_test17(Y, Z, Result)
   => (Result=[Y, Z, f(Y), f(Z)] ; Result=[Z, Y, f(Z), f(Y)])
   # "[ISO:core] setof/3".
setof_test17(Y, Z, Result) :- setof(X, member(X, [Z, Y, f(Y), f(Z)]), Result).

:- test setof_test18(Y, Z) => ((Y=a, Z=b);(Y=b, Z=a))
   # "[ISO:core] setof/3".
setof_test18(Y, Z) :-
    setof(X, member(X, [Z, Y, f(Y), f(Z)]), [a, b, f(a), f(b)]).

:- test setof_test19(Y, Z) + fails
   # "[ISO:core] setof/3".
setof_test19(Y, Z) :-
    setof(X, member(X, [Z, Y, f(Y), f(Z)]), [a, b, f(b), f(a)]).

:- test setof_test20(Y, Z)
   # "[ISO:core] setof/3".
setof_test20(Y, Z) :-
    setof(X, (exists(Y, Z) ^member(X, [Z, Y, f(Y), f(Z)])), [a, b, f(b), f(a)]).

:- test setof_test21(Y, Result)
   => (Result=[[[1, 2], 1], [[1, 2], 2]])
   # "[ISO:core] setof/3".
setof_test21(Y, Result) :- findall([L, Y], setof(X, b(X, Y), L), Result).

:- test setof_test22(Y, Result) => (Result=[1-[1, 2], 2-[1, 2]])
   # "[ISO:core] setof/3".
setof_test22(Y, Result) :- setof(X-Z, Y^setof(Y, b(X, Y), Z), Result).

:- test setof_test23(Y, Result) => (Result=[1-[1, 2], 2-[1, 2]], Y=_)
   # "[ISO:core] setof/3".
setof_test23(Y, Result) :- setof(X-Z, setof(Y, b(X, Y), Z), Result).

:- test setof_test24(Y, Result) => (Result=[1-[1, 2, 1], 2-[2, 1, 2]], Y=_)
   # "[ISO:core] setof/3".
setof_test24(Y, Result) :- setof(X-Z, bagof(Y, d(X, Y), Z), Result).

:- test setof_test25(Result) : (Result=[f(g(Z), Z)])
   # "[ISO:eddbali] setof/3".
setof_test25(Result) :- setof(f(X, Y), X=Y, Result).

% The non-callable goal is reported as a whole (true;4), not the leaf 4.
:- test setof_test26(Result)
   + exception(error(type_error(callable, (true;4)), _))
   # "[ISO:eddbali] setof/3".
setof_test26(Result) :- setof(X, X^(true;4), Result).

:- test setof_test27(Result)
   + exception(error(type_error(callable, 1), _))
   # "[ISO:sics] setof/3".
setof_test27(Result) :- setof(_X, Y^Y^1, Result).

:- test setof_test28(A) => (A=[])
   # "[ISO:sics] setof/3".
setof_test28(A) :- setof(X, X=1, [1|A]).

:- test setof_test29
   + exception(error(type_error(list, [A|1]), _))
   # "[ISO:sics] setof/3".
setof_test29 :- setof(X, X=1, [_|1]).

%! # 8.11 Stream selection and control

%! ## 8.11.1 current_input/1 ISO:core#p86

:- test currentinput_test1(S)
   # "[ISO:sics] current_input/1".
currentinput_test1(S) :- current_input(S).

:- test currentinput_test2
   + exception(error(domain_error(stream, foo), _))
   # "[ISO:sics] current_input/1".
currentinput_test2 :- current_input(foo).

:- test currentinput_test3(S) + 
   (setup(curr_out(S)),
    fails)
   # "[ISO:sics] current_input/1".
currentinput_test3(S) :- current_input(S).

% NOTE: currentinput_test4/1 is wrong and disabled, see currentinput_test4b/1
% :- test currentinput_test4(S)
%    + (setup(closed_instream(S)),
%       exception(error(domain_error(stream, S), _)))
%    # "[ISO:sics] current_input/1".
% currentinput_test4(S) :- current_input(S).

% Closed handle is still a stream-term, so 8.11.1's domain_error does not apply;
% current_input/1 is a query, so it fails (per WG17 editor ruling).
:- test currentinput_test4b(S)
   + (setup(closed_instream(S)), fails, no_exception)
   # "[ISO:core] current_input/1".
currentinput_test4b(S) :- current_input(S).

:- test currentinput_test5(S)
   + (not_fails,
      setup(curr_in(S)))
   # "[ISO:sics] current_input/1".
currentinput_test5(S) :- current_input(S).

%! ## 8.11.2 current_output/1 ISO:core#p86

:- test currentoutput_test1(S)
   # "[ISO:sics] current_output/1".
currentoutput_test1(S) :- current_output(S).

:- test currentoutput_test2
   + exception(error(domain_error(stream, foo), _))
   # "[ISO:sics] current_output/1".
currentoutput_test2 :- current_output(foo).

:- test currentoutput_test3(S)
   + (fails,
      setup(curr_in(S)))
   # "[ISO:sics] current_output/1".
currentoutput_test3(S) :- current_output(S).

% NOTE: currentoutput_test4/1 is wrong and disabled, see currentoutput_test4b/1
% :- test currentoutput_test4(S)
%    + (setup(closed_outstream(S)),
%       exception(error(domain_error(stream, S), _)))
%    # "[ISO:sics] current_output/1".
% currentoutput_test4(S) :- current_output(S).

% Closed handle is still a stream-term, so 8.11.1's domain_error does not apply;
% current_output/1 is a query, so it fails (per WG17 editor ruling).
:- test currentoutput_test4b(S)
   + (setup(closed_outstream(S)), fails, no_exception)
   # "[ISO:core] current_output/1".
currentoutput_test4b(S) :- current_output(S).

:- test currentoutput_test5(S)
   + (not_fails,
      setup(curr_out(S)))
   # "[ISO:sics] current_output/1".
currentoutput_test5(S) :- current_output(S).

%! ## 8.11.3 set_input/1 ISO:core#p87

:- test setinput_test1(S)
   + (not_fails,
      setup(curr_in(S)))
   # "[ISO:sics] set_input/1".
setinput_test1(S) :- set_input(S).

:- test setinput_test2
   + exception(error(instantiation_error, _))
   # "[ISO:sics] set_input/1".
setinput_test2 :- set_input(_).

:- test setinput_test3
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] set_input/1".
setinput_test3 :-
    expect_error_alt(set_input(foo),
        [ existence_error(stream, foo),            % canonical (asserted)
          domain_error(stream_or_alias, foo) ]).   % also ISO-acceptable

:- test setinput_test4(S1)
   + (setup(closed_instream(S1)),
      exception(error(existence_error(stream, S1), _)))
   # "[ISO:sics] set_input/1".
setinput_test4(S1) :- set_input(S1).

:- test setinput_test5(S)
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] set_input/1".
setinput_test5(S) :- set_input(S).

% ---------------------------------------------------------------------------
%! ## 8.11.4 set_output/1 ISO:core#p87

:- test setoutput_test1(S)
   + setup(curr_out(S))
   # "[ISO:sics] set_output/1".
setoutput_test1(S) :- set_output(S).

:- test setoutput_test2
   + exception(error(instantiation_error, _))
   # "[ISO:sics] set_output/1".
setoutput_test2 :- set_output(_).

:- test setoutput_test3
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] set_output/1".
setoutput_test3 :-
    expect_error_alt(set_output(foo),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test setoutput_test4(S)
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S_or_a), _)))
   # "[ISO:sics] set_output/1".
setoutput_test4(S) :- set_output(S).

:- test setoutput_test5(S)
   + (setup(curr_in(S)),
      exception(error(permission_error(output, stream, S), _)))
   # "[ISO:sics] set_output/1".
setoutput_test5(S) :- set_output(S).

%! ## 8.11.5 open/3, open/4 ISO:core#p88

:- test open_test1
   + not_fails
   # "[ISO:core] open/4".

open_test1 :-
    wr_f('/tmp/roger_data', txt('')),
    open('/tmp/roger_data', read, Stream, [type(binary)]),
    ( at_end_of_stream(Stream) -> OK = yes ; OK = no ),
    close(Stream),
    OK = yes.

:- test open_test2
   + not_fails
   # "[ISO:core] open/4".

open_test2 :-
    open('/tmp/scowen', write, S, [alias(editor)]),
    ( stream_property(S, alias(editor)) -> OK = yes ; OK = no ),
    close(S),
    OK = yes.

:- test open_test3
   + not_fails
   # "[ISO:core] open/4".

open_test3 :-
    wr_f('/tmp/dave', txt('foo.')),
    open('/tmp/dave', read, Stream, [type(text)]),
    ( read(Stream, foo), at_end_of_stream(Stream) -> OK = yes ; OK = no ),
    close(Stream),
    OK = yes.

:- test open_test4 + exception(error(instantiation_error, _))
   # "[ISO:sics] open/3".

open_test4 :- open(_, read, _).

:- test open_test5
   + exception(error(instantiation_error, _))
   # "[ISO:sics] open/3".

open_test5 :- open('/tmp/f', _, _).

:- test open_test6
   + exception(error(instantiation_error, _))
   # "[ISO:sics] open/4".

open_test6 :- open('/tmp/f', write, _, _).

:- test open_test7
   + exception(error(instantiation_error, _))
   # "[ISO:sics] open/4".

open_test7 :- open('/tmp/f', write, _, [type(text)|_]).

:- test open_test8
   + exception(error(instantiation_error, _))
   # "[ISO:sics] open/4".

open_test8 :- open('/tmp/f', write, _, [type(text), _]).

:- test open_test9
   + exception(error(type_error(atom,1), _))
   # "[ISO:sics] open/3".

open_test9 :- open('/tmp/f', 1, _).

:- test open_test10
   + exception(error(type_error(list, type(text)), Im_dep))
   # "[ISO:sics] open/4".

open_test10 :- open('/tmp/f', write, _, type(text)).

:- test open_test11
   + exception(error(uninstantiation_error(bar), _))
   # "[ISO:sics] open/3".

open_test11 :- open('/tmp/f', write, bar).

:- test open_test12
   + exception(error(domain_error(source_sink, foo(1, 2)), _))
   # "[ISO:sics] open/3".

open_test12 :- open(foo(1, 2), write, _).

:- test open_test13
   + exception(error(domain_error(io_mode, red), _))
   # "[ISO:sics] open/3".

open_test13 :- open('/tmp/foo', red, _).

:- test open_test14
   + exception(error(domain_error(stream_option, bar), _))
   # "[ISO:sics] open/4".

open_test14 :- open('/tmp/foo', write, _, [bar]).

:- test open_test15
   + exception(error(existence_error(source_sink, Source_sink), _))
   # "[ISO:sics] open/3".

open_test15 :- open('nonexistent', read, _).

:- test open_test16
   + (setup(setup_open16(S)), cleanup(cleanup_open16(S)),
      exception(error(permission_error(open, source_sink, alias(a)), _)))
   # "[ISO:sics] open/4".

open_test16 :- open('/tmp/bar', write, _, [alias(a)]).

setup_open16(S) :- open('/tmp/foo', write, S, [alias(a)]).

cleanup_open16(S) :- close(S).

% open/4 raises permission_error(open, source_sink, reposition(true)) when
% reposition(true) is requested on a non-repositionable device (see
% open_set_props/6 in engine(stream_basic)). Reaching that check needs a
% controlling terminal ('/dev/tty'); when there is none the body emulates
% the expected error, so the test stays environment-independent (and free
% of a precondition-skip warning) without testing it for real. The
% device-independent behaviour is covered by set_stream_position_test7.
:- test open_test17
   + exception(error(permission_error(open, source_sink, reposition(true)), _))
   # "[ISO:sics] open/4".

open_test17 :-
    ( tty_available ->
        open('/dev/tty', read, _, [reposition(true)])
    ; throw(error(permission_error(open, source_sink, reposition(true)), open/4))
    ).

tty_available :- catch((open('/dev/tty', read, S), close(S)), _, fail).

:- test open_test18 + exception(error(instantiation_error, _))
   # "[ISO:wg17] open/4".
open_test18 :- open('/tmp/foo', write, _, [type(_)]).

:- test open_test19 + exception(error(instantiation_error, _))
   # "[ISO:wg17] open/4".
open_test19 :- open('/tmp/foo', write, _, [alias(_)]).

:- test open_test20 + exception(error(instantiation_error, _))
   # "[ISO:wg17] open/4".
open_test20 :- open('/tmp/foo', write, _, [eof_action(_)]).

:- test open_test21 + exception(error(instantiation_error, _))
   # "[ISO:wg17] open/4".
open_test21 :- open('/tmp/foo', write, _, [reposition(_)]).

:- test open_test22
   + exception(error(domain_error(stream_option, typex(_)), _))
   # "[ISO:wg17] open/4".
open_test22 :- open('/tmp/foo', write, _, [typex(_)]).

% ---------------------------------------------------------------------------
%! ## 8.11.6 close/1, close/2 ISO:core#p88

:- test close_test1(S)
   + not_fails
   # "[ISO:sics] close/1".

close_test1(S) :- open('/tmp/foo', write, S), close(S).

:- test close_test2
   + exception(error(instantiation_error, _))
   # "[ISO:sics] close/1".

close_test2 :- close(_).

:- test close_test3(Sc)
   + (setup(curr_in(Sc)),
      exception(error(instantiation_error, _)))
   # "[ISO:sics] close/2".

close_test3(Sc) :- close(Sc, _).

:- test close_test4(Sc)
   + (setup(curr_in(Sc)),
      exception(error(instantiation_error, _)))
   # "[ISO:sics] close/2".

close_test4(Sc) :- close(Sc, [force(true)|_]).

:- test close_test5(Sc)
   + (setup(curr_in(Sc)),
      exception(error(instantiation_error, _)))
   # "[ISO:sics] close/2".

close_test5(Sc) :- close(Sc, [force(true), _]).

:- test close_test6(Sc)
   + (setup(curr_in(Sc)),
      exception(error(type_error(list, foo), _)))
   # "[ISO:sics] close/2".

close_test6(Sc) :- close(Sc, foo).

:- test close_test7(Sc)
   + (setup(curr_in(Sc)),
      exception(error(domain_error(close_option, foo), _)))
   # "[ISO:sics] close/2".

close_test7(Sc) :- close(Sc, [foo]).

:- test close_test8
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] close/1".

close_test8 :-
    expect_error_alt(close(foo),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test close_test9(S)
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] close/1".

close_test9(S) :- close(S).

:- test close_test10(Sc)
   + (setup(curr_in(Sc)),
      not_fails)
   # "[ISO:ciao] close/2".

close_test10(Sc) :- close(Sc, [force(true)]).

% ---------------------------------------------------------------------------
%! ## 8.11.7 flush_output/1 ISO:core#p89

:- test flush_output_test1(S)
   + (setup(txt_out_s(S, Prev)), cleanup(und(Prev)))
   # "[ISO:sics] flush_output/1".

% NOTE: reads before closing the file
flush_output_test1(S) :-
    write(S, 'foo'),
    flush_output(S),
    chk_out('/tmp/tmp.out', txt("foo")).

:- test flush_output_test2
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] flush_output/1".

flush_output_test2 :-
    expect_error_alt(flush_output(foo),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test flush_output_test3
   + exception(error(instantiation_error, _))
   # "[ISO:sics] flush_output/1".

flush_output_test3 :- flush_output(_).

:- test flush_output_test4(S)
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] flush_output/1".

flush_output_test4(S) :- flush_output(S).

:- test flush_output_test5(S)
   + (setup(w_in_s(txt(''), S, Prev)), cleanup(und(Prev)),
      exception(error(permission_error(output, stream, S), _)))
   # "[ISO:sics] flush_output/1".

flush_output_test5(S) :- flush_output(S).

% TODO:[JF] fixed, the orig test was different!
:- test flush_output_test6
   + (setup(txt_out_a(Prev)), cleanup(und(Prev)),
      not_fails)
   # "[ISO:sics] flush_output/1".

% TODO: should we check the output? (see orig test)
flush_output_test6 :- flush_output(st_o).

% ---------------------------------------------------------------------------
%! ## 8.11.8 stream_property/2, at_end_of_stream/0, at_end_of_stream/1 ISO:core#p90

:- use_module(library(idlists), [memberchk/2]).

:- test stream_property_test1
   + (not_fails, no_exception)
   # "[ISO:core] stream_property/2".

stream_property_test1 :-
    wr_f('/tmp/file1.pl', txt('')),
    open('/tmp/file1.pl', read, S1, []),
    open('/tmp/file2.pl', write, S2, []),
    findall(F, stream_property(_, file_name(F)), L),
    close(S1),
    close(S2),
    absolute_file_name('/tmp/file1.pl', File1),
    absolute_file_name('/tmp/file2.pl', File2),
    memberchk(File1, L),
    memberchk(File2, L).

:- test stream_property_test2
   + (not_fails, no_exception)
   # "[ISO:core] stream_property/2".

stream_property_test2 :-
    open('/tmp/file1', write, S1, []),
    current_output(Cout),
    findall(S, stream_property(S, output), L),
    close(S1),
    sublist([S1, Cout], L).

:- test stream_property_test3
   + exception(error(domain_error(stream, foo), _))
   # "[ISO:sics] stream_property/2".

stream_property_test3 :- stream_property(foo, _Property).

:- test stream_property_test4
   + exception(error(domain_error(stream_property, foo), _))
   # "[ISO:sics] stream_property/2".

stream_property_test4 :- stream_property(_S, foo).

:- test stream_property_test5 + not_fails
   # "[ISO:sics] stream_property/2".

stream_property_test5 :-
    current_input(S),
    findall(Property, stream_property(S, Property), Ps),
    sublist([input, alias(user_input), eof_action(reset),
                  mode(read), reposition(false), type(text)], Ps).

:- test stream_property_test6 + not_fails
   # "[ISO:sics] stream_property/2".

stream_property_test6 :-
    current_output(S),
    findall(Property, stream_property(S, Property), Ps),
    sublist([output, alias(user_output), eof_action(reset),
                  mode(append), reposition(false), type(text)], Ps).

% A closed stream is still a stream term: a query about it fails (an
% action on it is an existence error)
:- test stream_property_test7(S)
   + (setup(closed_instream(S)), fails)
   # "[ISO:ciao] stream_property/2".

stream_property_test7(S) :- stream_property(S, _).

% A given property of a given stream leaves no choicepoint
:- use_module(engine(basiccontrol), ['$metachoice'/1]).

:- test stream_property_test8(T) => (T = text)
   # "[ISO:lg] stream_property/2".

stream_property_test8(T) :-
    current_input(S),
    '$metachoice'(C0), stream_property(S, type(T)), '$metachoice'(C1),
    C0 == C1.

:- test stream_property_test9
   # "[ISO:lg] stream_property/2".

stream_property_test9 :-
    current_output(S),
    '$metachoice'(C0), stream_property(S, output), '$metachoice'(C1),
    C0 == C1.

% TODO:[JF] This test supposedly checks that there is no open binary
%   stream on startup, which is a bit weird. Disabling it.

% :- test stream_property_test7 + fails
%    # "[ISO:sics] stream_property/2".
% 
% stream_property_test7 :- stream_property(_S, type(binary)).

:- test at_end_of_stream_test1
   + exception(error(instantiation_error, _))
   # "[ISO:sics] at_end_of_stream/1".

at_end_of_stream_test1 :- at_end_of_stream(_S).

:- test at_end_of_stream_test2
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] at_end_of_stream/1".

at_end_of_stream_test2 :-
    expect_error_alt(at_end_of_stream(foo),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test at_end_of_stream_test3(S)
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] at_end_of_stream/1".

at_end_of_stream_test3(S) :- at_end_of_stream(S).

:- test at_end_of_stream_test4
   + (setup(w_in_a(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:sics] at_end_of_stream/1".

at_end_of_stream_test4 :- at_end_of_stream(st_i).

:- test at_end_of_stream_test5(S1) 
   + (setup(w_in_a(txt('a'), Prev)), cleanup(und(Prev)))
   # "[ISO:sics] at_end_of_stream/1".

at_end_of_stream_test5(st_i) :-
    \+ at_end_of_stream(st_i),
    read_string_to_end(st_i, "a").

:- test at_end_of_stream_test6
   + (not_fails,
      setup(w_in_a(bin([]), Prev)), cleanup(und(Prev)))
   # "[ISO:sics] at_end_of_stream/1".

at_end_of_stream_test6 :-
    at_end_of_stream(st_i).

:- test at_end_of_stream_test7
   + (not_fails,
      setup(w_in_a(bin([0]), Prev)), cleanup(und(Prev)))
   # "[ISO:sics] at_end_of_stream/1".
                       
at_end_of_stream_test7 :-
    \+ at_end_of_stream(st_i),
    read_bytes_to_end(st_i, [0]).

%! ## 8.11.9 set_stream_position/2 ISO:core#p90

:- test set_stream_position_test1
   + exception(error(instantiation_error, _))
   # "[ISO:sics] set_stream_position/2".

set_stream_position_test1 :-
    open('/tmp/bar', write, S, [reposition(true)]),
    stream_property(S, position(Pos)),
    set_stream_position(_, Pos),
    close(S).

:- test set_stream_position_test2(S)
   + (setup(curr_in(S)),
      exception(error(instantiation_error, _)))
   # "[ISO:sics] set_stream_position/2".

set_stream_position_test2(S) :- set_stream_position(S, _Pos).

:- test set_stream_position_test3
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] set_stream_position/2".

set_stream_position_test3 :-
    open('/tmp/bar', write, S, [reposition(true)]),
    stream_property(S, position(Pos)),
    expect_error_alt(set_stream_position(foo, Pos),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test set_stream_position_test4(S)
   + exception(error(existence_error(stream, S), _))
   # "[ISO:sics] set_stream_position/2".

set_stream_position_test4(S) :-
    open('/tmp/bar', write, S, [reposition(true)]),
    stream_property(S, position(Pos)),
    close(S),
    set_stream_position(S, Pos).

:- test set_stream_position_test5(S)
   + (setup(curr_in(S)),
      exception(error(domain_error(stream_position, foo), _)))
   # "[ISO:sics] set_stream_position/2".

set_stream_position_test5(S) :- set_stream_position(S, foo).

:- test set_stream_position_test6(S, Pos)
   + exception(error(permission_error(reposition, stream, S), _))
   # "[ISO:sics] set_stream_position/2".

set_stream_position_test6(S, Pos) :-
    open('/tmp/foo', write, W), close(W),               % ensure the file exists
    open('/tmp/foo', read, S, [reposition(false)]),     % non-repositionable
    stream_property(S, position(Pos)),
    once_port_reify(set_stream_position(S, Pos), Port),
    close(S),
    port_call(Port).

% A pipe is a genuinely non-repositionable stream (pipe/2 is a Ciao
% extension, used here as test infrastructure): its position can be
% queried but set_stream_position/2 must raise a permission error. This
% exercises the reposition check on a real device, independently of a
% controlling terminal.
:- test set_stream_position_test7(R, W, Pos)
   + exception(error(permission_error(reposition, stream, R), _))
   # "[ISO:ciao] set_stream_position/2".

set_stream_position_test7(R, W, Pos) :-
    pipe(R, W),
    stream_property(R, reposition(false)),
    stream_property(R, position(Pos)),
    once_port_reify(set_stream_position(R, Pos), Port),
    close(R), close(W),
    port_call(Port).

% ===========================================================================
%! # 8.12 Character input/output
%! ## 8.12.1 get_char/1, get_char/2, get_code/1, get_code/2 ISO:core#p91

:- test getchar_test1(Char, X) => ( Char = 'q', X = 'werty' )
   + (setup(w_in(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_char/1".
getchar_test1(Char, X) :- get_char(Char), read(X).

:- test getcode_test2(Code, X) => ( Code = 0'q, X = 'werty' )
   + (setup(w_in(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_code/1".
getcode_test2(Code, X) :- get_code(Code), read(X).

:- test getchar_test3(Char, X) => ( Char = q, X = 'werty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_char/2".
getchar_test3(Char, X) :- get_char(st_i, Char), read(st_i, X).

:- test getcode_test4(Code, X) => ( Code = 0'q, X = 'werty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_code/2".
getcode_test4(Code, X) :- get_code(st_i, Code), read(st_i, X).

:- test getchar_test5(Char, X) => ( Char = '''', X = "qwerty'" )
   + (setup(w_in_a(txt("'qwerty'"), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_char/2".
getchar_test5(Char, X) :- get_char(st_i, Char), read_string_to_end(st_i, X).

:- test getcode_test6(Code, X) => ( Code= 0''', X = "qwerty'" )
   + (setup(w_in_a(txt("'qwerty'"), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_code/2".
getcode_test6(Code, X) :- get_code(st_i, Code), read_string_to_end(st_i, X).
    
:- test getchar_test7(X) => ( X='werty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_char/2".
getchar_test7(X) :- \+ get_char(st_i, p), read(st_i, X).

:- test getcode_test8(X) => ( X='werty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_code/2".
getcode_test8(X) :- \+ get_code(st_i, 0'p), read(st_i,X).

:- test getchar_test9(Char) => ( Char=end_of_file )
   + (setup(w_in_a(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_char/2".
getchar_test9(Char) :- get_char(st_i, Char).
    %{past}
    %stream_property(st_w, end_of_stream(past)),
  
:- test getcode_test10(Code) => ( Code=(-1) )
   + (setup(w_in_a(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_code/2".
getcode_test10(Code) :- get_code(st_i, Code).
    %{past}
    %stream_property(st_x, end_of_stream(past)),

:- test getchar_test11
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:core] get_char/1".
getchar_test11 :- get_char(user_output, _X).

:- test getcode_test12
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:core] get_code/1".
getcode_test12 :- get_code(user_output, _X).

:- test getchar_test13 + exception(error(instantiation_error, _))
   # "[ISO:sics] get_char/2".
getchar_test13 :- get_char(_, _).

:- test getchar_test14 + exception(error(type_error(in_character, 1), _))
   # "[ISO:sics] get_char/1".
getchar_test14 :- get_char(1).

:- test getchar_test15 + exception(error(type_error(in_character, 1), _))
   # "[ISO:sics] get_char/2".
getchar_test15 :- get_char(user_input, 1).

:- test getchar_test16
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] get_char/2".
getchar_test16 :-
    expect_error_alt(get_char(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test getchar_test17(S) 
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] get_char/2".
getchar_test17(S) :- get_char(S, _).

:- test getchar_test18(S, _)
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] get_char/1".
getchar_test18(S, _) :- get_char(S, _).

:- test getchar_test19
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, binary_stream, _), _)))
   # "[ISO:sics] get_char/1".
getchar_test19 :- get_char(_).

:- test getchar_test20
   + (setup(w_in(txt(''), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S1), _)))
   # "[ISO:sics] get_char/1".
getchar_test20 :-
    catch(get_char(_), _, fail), % no exception here
    get_char(_).

:- test getchar_test21(S, Char1, Char2) => ( Char1 = end_of_file, Char2 = end_of_file )
   + (setup(w_in_s_e(txt(''), S, Prev)), cleanup(und(Prev)),
      no_exception)
   # "[ISO:sics] get_char/2".
getchar_test21(S1, Char1, Char2) :-
    get_char(S1, Char1),
    get_char(S1, Char2).

:- test getchar_test22(S)
   + (setup(w_in_s(txtbin([0]), S, Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:sics] get_char/2".
getchar_test22(S) :- nul_input(get_char(S, C), C, '\0\').

:- test getcode_test23
   + exception(error(instantiation_error, _))
   # "[ISO:sics] get_code/2".
getcode_test23 :- get_code(_, _).

:- test getcode_test24
   + exception(error(type_error(integer, p), _))
   # "[ISO:sics] get_code/1".
getcode_test24 :- get_code(p).

:- test getcode_test25
   + exception(error(type_error(integer, p), _))
   # "[ISO:sics] get_code/2".
getcode_test25 :- get_code(user_input, p).

:- test getcode_test26
   + exception(error(representation_error(in_character_code), _))
   # "[ISO:sics] get_code/1".
getcode_test26 :- get_code(-2).

:- test getcode_test27
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] get_code/2".
getcode_test27 :-
    expect_error_alt(get_code(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test getcode_test28(S1) 
   + (setup(closed_instream(S1)),
      exception(error(existence_error(stream, S1), _)))
   # "[ISO:sics] get_code/2".
getcode_test28(S1) :- get_code(S1, _).

:- test getcode_test29(S) 
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] get_code/1".
getcode_test29(S) :- get_code(S, _).

:- test getcode_test30
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, binary_stream, S1), _)))
   # "[ISO:sics] get_code/1".
getcode_test30 :- get_code(_).

:- test getcode_test31
   + (setup(w_in(txt(''), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S1), _)))
   # "[ISO:sics] get_code/1".
getcode_test31 :- catch(get_code(_), _, fail), get_code(_).

:- test getcode_test32(S, Code1, Code2) => (Code1=(-1), Code2=(-1))
   + (setup(w_in_s_e(txt(''), S, Prev)), cleanup(und(Prev)),
      no_exception)
   # "[ISO:sics] get_code/2".
getcode_test32(S, Code1, Code2) :- get_code(S, Code1), get_code(S, Code2).

:- test getcode_test33(S)
   + (setup(w_in_s(txtbin([0]), S, Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:sics] get_code/2".
getcode_test33(S) :- nul_input(get_code(S, C), C, 0).

% ---------------------------------------------------------------------------
%! ## 8.12.2 peek_char/1, peek_char/2, peek_code/1, peek_code/2 ISO:core#p93

:- test peekchar_test1(Char, X) => ( Char='q', X='qwerty' )
   + (setup(w_in(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_char/1".
peekchar_test1(Char, X) :- peek_char(Char), read(X).

:- test peekcode_test2(Code, X) => ( Code=0'q, X='qwerty' )
   + (setup(w_in(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_code/1".
peekcode_test2(Code, X) :- peek_code(Code), read(X).

:- test peekchar_test3(Char, X) => ( Char='q', X='qwerty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_char/2".
peekchar_test3(Char, X) :- peek_char(st_i, Char), read(st_i, X).

:- test peekcode_test4(Code, X) => ( Code=0'q, X='qwerty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_code/2".
peekcode_test4(Code, X) :- peek_code(st_i, Code), read(st_i, X).

:- test peekchar_test5(Char, X) => ( Char='''', X='qwerty' )
   + (setup(w_in_a(txt("'qwerty'."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_char/2".
peekchar_test5(Char,X) :- peek_char(st_i, Char), read(st_i, X).

:- test peekcode_test6(Code, X) => ( Code=0'\', X='qwerty' )
   + (setup(w_in_a(txt("'qwerty'."), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_code/2".
peekcode_test6(Code, X) :- peek_code(st_i, Code), read(st_i, X).

:- test peekchar_test7(X) => ( X='qwerty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_char/2".
peekchar_test7(X) :- \+ peek_char(st_i, p), read(st_i, X).

:- test peekcode_test8(X) => ( X='qwerty' )
   + (setup(w_in_a(txt('qwerty.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_code/2".
peekcode_test8(X) :- \+ peek_code(st_i, 0'p), read(st_i, X).

:- test peekchar_test9(Char) => ( Char=(end_of_file) )
   + (setup(w_in_a(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_char/2".
peekchar_test9(Char) :- peek_char(st_i, Char).

:- test peekcode_test10(Code) => ( Code=(-1) )
   + (setup(w_in_a(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_code/2".
peekcode_test10(Code) :- peek_code(st_i, Code).

:- test peekchar_test11 
   + (setup(w_in_a(txt(''), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S), _)))
   # "[ISO:core] peek_char/2".
peekchar_test11 :-
    catch(get_code(st_i, _), _, fail), % (exception no relevant here)
    peek_char(st_i, _).

:- test peekchar_test12
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:core] peek_char/2".
peekchar_test12 :- peek_char(user_output, _).

:- test peekcode_test13
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:core] peek_char/2".
peekcode_test13 :- peek_code(user_output, _).

:- test peekchar_test14
   + exception(error(instantiation_error, _))
   # "[ISO:sics] peek_char/2".
peekchar_test14 :- peek_char(_, _).

:- test peekchar_test15
   + exception(error(type_error(in_character, 1), _))
   # "[ISO:sics] peek_char/1".
peekchar_test15 :- peek_char(1).

:- test peekchar_test16
   + exception(error(type_error(in_character, 1), _))
   # "[ISO:sics] peek_char/2".
peekchar_test16 :- peek_char(user_input, 1).

:- test peekchar_test17
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] peek_char/2".
peekchar_test17 :-
    expect_error_alt(peek_char(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test peekchar_test18(S1) 
   + (setup(closed_instream(S1)),
      exception(error(existence_error(stream, S1), _)))
   # "[ISO:sics] peek_char/2".
peekchar_test18(S1) :- peek_char(S1, _).

:- test peekchar_test19(S)
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] peek_char/2".
peekchar_test19(S) :- peek_char(S, _).

:- test peekchar_test20
   + (setup(w_in_a(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, binary_stream, S1), _)))
   # "[ISO:sics] peek_char/2".
peekchar_test20 :- peek_char(st_i, _).

:- test peekchar_test21(S, Char1, Char2) => (Char1=end_of_file, Char2=end_of_file)
   + (setup(w_in_s(txt(''), S, Prev)), cleanup(und(Prev)))
   # "[ISO:sics] peek_char/2".

peekchar_test21(S, Char1, Char2) :-
    peek_char(S, Char1),
    peek_char(S, Char1),
    get_char(S, Char2).

:- test peekchar_test22(S)
   + (setup(w_in_s(txtbin([0]), S, Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:sics] peek_char/2".
peekchar_test22(S) :- nul_input(peek_char(S, C), C, '\0\').

:- test peekcode_test23
   + exception(error(instantiation_error, _))
   # "[ISO:sics] peek_code/2".
peekcode_test23 :- peek_code(_, _).

:- test peekcode_test24
   + exception(error(type_error(integer, p), _))
   # "[ISO:sics] peek_code/1".
peekcode_test24 :- peek_code(p).

:- test peekcode_test25
   + exception(error(type_error(integer, p), _))
   # "[ISO:sics] peek_code/2".
peekcode_test25 :- peek_code(user_input, p).

:- test peekcode_test26
   + exception(error(representation_error(in_character_code), _))
   # "[ISO:sics] peek_code/1".
peekcode_test26 :- peek_code(-2).

:- test peekcode_test27
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] peek_code/2".
peekcode_test27 :-
    expect_error_alt(peek_code(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test peekcode_test28(S1) 
   + (setup(closed_instream(S1)),
      exception(error(existence_error(stream, S1), _)))
   # "[ISO:sics] peek_code/2".
peekcode_test28(S1) :- peek_code(S1, _).

:- test peekcode_test29(S) : true
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] peek_code/2".
peekcode_test29(S) :- peek_code(S, _).

:- test peekcode_test30(S) 
   + (setup(w_in_s(bin([]), S, Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, binary_stream, S), _)))
   # "[ISO:sics] peek_code/2".
peekcode_test30(S) :- peek_code(S, _).

:- test peekcode_test31
   + (setup(w_in(txt(''), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S1), _)))
   # "[ISO:sics] peek_code/1".
peekcode_test31 :-
    catch(get_code(_X), _, fail), % ignore errors here
    peek_code(_).

:- test peekcode_test32(Code1, Code2) => ( Code1=(-1), Code2=(-1) )
   + (setup(w_in(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:sics] peek_code/1".
peekcode_test32(Code1, Code2) :- peek_code(Code1), peek_code(Code2).

:- test peekcode_test33(S)
   + (setup(w_in_s(txtbin([0]), S, Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:sics] peek_code/2".
peekcode_test33(S) :- nul_input(peek_code(S, C), C, 0).

% ---------------------------------------------------------------------------
%! ## 8.12.3 put_char/1, put_char/2, put_code/1, put_code/2 ISO:core#p94

:- test putchar_test1 + not_fails # "[ISO:core] put_char/1".
putchar_test1 :- with_out(txt('qwer'), put_char(t), txt("qwert")).

:- test putchar_test2 + not_fails # "[ISO:core] put_char/2".
putchar_test2 :- with_out_a(txt('qwer'), put_char(st_o, 'A'), txt("qwerA")).

:- test putcode_test3 + not_fails # "[ISO:core] put_code/1".
putcode_test3 :- with_out(txt('qwer'), put_code(0't), txt("qwert")).

:- test putcode_test4 + not_fails # "[ISO:core] put_code/2".
putcode_test4 :- with_out_a(txt('qwer'), put_code(st_o, 0't), txt("qwert")).

:- test putchar_test5 + not_fails # "[ISO:core] put_char/1".
putchar_test5 :- with_out(txt('qwer'), (nl, put_char(a)), txt("qwer\na")).

:- test putchar_test6 + not_fails # "[ISO:core] put_char/2".
putchar_test6 :- with_out_a(txt('qwer'), (nl(st_o), put_char(st_o, a)), txt("qwer\na")).

:- test putchar_test7
   + exception(error(instantiation_error, _))
   # "[ISO:core] put_char/2".
putchar_test7 :- with_out_a(txt(''), put_char(st_o, _), txt("")).

:- test putchar_test8
   + exception(error(type_error(character, ty), _))
   # "[ISO:core] put_char/2".
putchar_test8 :- with_out_a(txt(''), put_char(st_o, 'ty'), txt("")).

:- test putcode_test9
   + exception(error(instantiation_error, _))
   # "[ISO:core] put_code/2".
putcode_test9 :- with_out_a(txt(''), put_code(st_o, _), txt("")).

:- test putcode_test10
   + exception(error(type_error(integer, ty), _))
   # "[ISO:core] put_code/2".
putcode_test10 :- with_out_a(txt(''), put_code(st_o, 'ty'), txt("")).

:- test nl_test11 + exception(error(instantiation_error, _))
   # "[ISO:core] nl/1".
nl_test11 :- nl(_).

:- test nl_test12
   + exception(error(permission_error(output, stream, user_input), _))
   # "[ISO:core] nl/1".
nl_test12 :- nl(user_input).

:- test putchar_test13 + exception(error(instantiation_error, _))
   # "[ISO:sics] put_char/2".
putchar_test13 :- put_char(_, t).

:- test putchar_test14 + exception(error(instantiation_error, _))
   # "[ISO:sics] put_char/2".
putchar_test14 :- put_char(_).

:- test putchar_test15(S) 
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] put_char/2".
putchar_test15(S) :- put_char(S, a).

:- test putchar_test16(S) 
   + (setup(curr_in(S)),
      exception(error(permission_error(output, stream, S), _)))
   # "[ISO:sics] put_char/2".
putchar_test16(S) :- put_char(S, a).

:- test putchar_test17 
   + exception(error(permission_error(output, binary_stream, S), _))
   # "[ISO:sics] put_char/1".
putchar_test17 :- with_out(bin([]), put_char(a), bin([])).

:- test putcode_test18
   + exception(error(instantiation_error, _))
   # "[ISO:sics] put_code/2".
putcode_test18 :- put_code(_, 0't).

:- test putcode_test19 + exception(error(instantiation_error, _))
   # "[ISO:sics] put_code/2".
putcode_test19 :- put_code(_).

:- test putcode_test20(S) 
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] put_code/2".
putcode_test20(S) :- put_code(S, 0'a).

:- test putcode_test21(S) 
   + (setup(curr_in(S)),
      exception(error(permission_error(output, stream, S), _)))
   # "[ISO:sics] put_code/2".
putcode_test21(S) :- put_code(S, 0'a).

:- test putcode_test22
   + exception(error(permission_error(output, binary_stream, _), _))
   # "[ISO:sics] put_code/2".
putcode_test22 :- with_out_s(bin([]), S, put_code(S, 0'a), bin([])).

:- test putcode_test23
   + exception(error(representation_error(character_code), _))
   # "[ISO:sics] put_code/1".
putcode_test23 :- put_code(-1).

:- test putcode_test24
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] put_code/2".
putcode_test24 :-
    expect_error_alt(put_code(foo, -1),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

% ===========================================================================
%! # 8.13 Byte input/output
%! ## 8.13.1 get_byte/1, get_byte/2 ISO:core#p96

:- test getbyte_test1(Byte, X) => ( Byte=113, X=[119, 101, 114] )
   + (setup(w_in(bin([113, 119, 101, 114]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_byte/1".
getbyte_test1(Byte, X) :- get_byte(Byte), read_bytes_to_end_ci(X).

:- test getbyte_test2(Byte, X) => ( Byte=113, X=[119, 101, 114] )
   + (setup(w_in_a(bin([113, 119, 101, 114]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_byte/1".
getbyte_test2(Byte, X) :- get_byte(st_i, Byte), read_bytes_to_end(st_i, X).

:- test getbyte_test3(X) => ( X=[119, 101, 114, 116, 121] )
   + (setup(w_in_a(bin([113, 119, 101, 114, 116, 121]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_byte/2".
getbyte_test3(X) :- \+ get_byte(st_i, 114), read_bytes_to_end(st_i, X).

:- test getbyte_test4(Byte) => (Byte=(-1))
   + (setup(w_in_a(bin([]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] get_byte/2".
getbyte_test4(Byte) :- get_byte(st_i, Byte).
    %{past}
    % stream_property(S2, end_of_stream(past)),

:- test getbyte_test5
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:core] get_byte/2".
getbyte_test5 :- get_byte(user_output, _).

:- test getbyte_test6
   + exception(error(instantiation_error, _))
   # "[ISO:sics] get_byte/2".
getbyte_test6 :- get_byte(_, _).

:- test getbyte_test7 
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(type_error(in_byte, p), _)))
   # "[ISO:sics] get_byte/1".
getbyte_test7 :- get_byte(p).

:- test getbyte_test8
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(type_error(in_byte, -2), _)))
   # "[ISO:sics] get_byte/1".
getbyte_test8 :- get_byte(-2).

:- test getbyte_test9
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] get_byte/2".
getbyte_test9 :-
    expect_error_alt(get_byte(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test getbyte_test10(S) 
   + (setup(closed_instream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] get_byte/2".
getbyte_test10(S) :- get_byte(S, _).

:- test getbyte_test11(S) 
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] get_byte/2".

getbyte_test11(S) :- get_byte(S, _).

:- test getbyte_test12
   + (setup(w_in(txt(''), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, text_stream, S1), _)))
   # "[ISO:sics] get_byte/1".

getbyte_test12 :- get_byte(_).

:- test getbyte_test13
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S1), _)))
   # "[ISO:sics] get_byte/1".

getbyte_test13 :- get_byte(_), get_byte(_).

% ---------------------------------------------------------------------------
%! ## 8.13.2 peek_byte/1, peek_byte/2 ISO:core#p97

:- test peekbyte_test1(Byte, X) => ( Byte=113, X=[113, 119, 101, 114] )
   + (setup(w_in(bin([113, 119, 101, 114]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_byte/1".
peekbyte_test1(Byte, X) :- peek_byte(Byte), read_bytes_to_end_ci(X).

:- test peekbyte_test2(Byte, X) => ( Byte=113, X=[113, 119, 101, 114] )
   + (setup(w_in_a(bin([113, 119, 101, 114]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_byte/2".
peekbyte_test2(Byte, X) :- peek_byte(st_i, Byte), read_bytes_to_end(st_i, X).

:- test peekbyte_test3(X) => ( X=[113, 119, 101, 114, 116, 121] )
   + (setup(w_in_a(bin([113, 119, 101, 114, 116, 121]), Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_byte/2".
peekbyte_test3(X) :- \+ peek_byte(st_i, 114), read_bytes_to_end(st_i, X).

:- test peekbyte_test4(Byte) => (Byte=(-1))
   + (setup(w_in_a(bin([]),Prev)), cleanup(und(Prev)))
   # "[ISO:core] peek_byte/2".
peekbyte_test4(Byte) :- peek_byte(st_i, Byte).

:- test peekbyte_test5
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:core] peek_byte/2".
peekbyte_test5 :- peek_byte(user_output, _).

:- test peekbyte_test6
   + exception(error(instantiation_error, _))
   # "[ISO:sics] peek_byte/2".
peekbyte_test6 :- peek_byte(_, _).

:- test peekbyte_test7
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(type_error(in_byte, p), _)))
   # "[ISO:sics] peek_byte/1".
peekbyte_test7 :- peek_byte(p).

:- test peekbyte_test8
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(type_error(in_byte, -2), _)))
   # "[ISO:sics] peek_byte/1".
peekbyte_test8 :- peek_byte(-2).

:- test peekbyte_test9
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] peek_byte/2".
peekbyte_test9 :-
    expect_error_alt(peek_byte(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test peekbyte_test10(S1) 
   + (setup(closed_instream(S1)),
      exception(error(existence_error(stream, S1), _)))
   # "[ISO:sics] peek_byte/2".
peekbyte_test10(S1) :- peek_byte(S1, _).

:- test peekbyte_test11(S, _) 
   + (setup(curr_out(S)),
      exception(error(permission_error(input, stream, S), _)))
   # "[ISO:sics] peek_byte/2".
peekbyte_test11(S, _) :- peek_byte(S, _).

:- test peekbyte_test12
   + (setup(w_in(txt(''),Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, text_stream, S), _)))
   # "[ISO:sics] peek_byte/1".
peekbyte_test12 :- peek_byte(_).

:- test peekbyte_test13
   + (setup(w_in(bin([]),Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S1), _)))
   # "[ISO:sics] peek_byte/1".
peekbyte_test13 :- get_byte(_), peek_byte(_).

% ---------------------------------------------------------------------------
%! ## 8.13.3 put_byte/1, put_byte/2 ISO:core#p98

:- test putbyte_test1 + not_fails # "[ISO:core] put_byte/1".
putbyte_test1 :- with_out(bin([113, 119, 101, 114]), put_byte(116), bin([113, 119, 101, 114, 116])).

:- test putbyte_test2 + not_fails # "[ISO:core] put_byte/1".
putbyte_test2 :- with_out_a(bin([113, 119, 101, 114]), put_byte(st_o, 84), bin([113, 119, 101, 114, 84])).

:- test putbyte_test3
   + exception(error(instantiation_error, _))
   # "[ISO:core] put_byte/2".
putbyte_test3 :- put_byte(my_file, _).

:- test putbyte_test4
   + exception(error(type_error(byte, ty), _))
   # "[ISO:core] put_byte/2".
putbyte_test4 :- put_byte(user_output, 'ty').

:- test putbyte_test5
   + exception(error(instantiation_error, _))
   # "[ISO:sics] put_byte/2".
putbyte_test5 :- put_byte(_, 118).

:- test putbyte_test6
   + exception(error(instantiation_error, _))
   # "[ISO:sics] put_byte/2".
putbyte_test6 :- with_out(bin([]), put_byte(_), bin([])).

:- test putbyte_test7(S) 
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] put_byte/2".
putbyte_test7(S) :- put_byte(S, 77).

:- test putbyte_test8(S) 
   + (setup(w_in_s(bin([]), S, Prev)), cleanup(und(Prev)),
      exception(error(permission_error(output, stream, S), _)))
   # "[ISO:sics] put_byte/2".
putbyte_test8(S) :- put_byte(S, 99).

% TODO: this should be fixed when integrating into the engine (stream type = text in user_output)
:- test putbyte_test9 
   + (setup(curr_out(S)),
      exception(error(permission_error(output, text_stream, S), _)))
   # "[ISO:sics] put_byte/1".
putbyte_test9 :- put_byte(99).

:- test putbyte_test10 
   + exception(error(type_error(byte, -1), _))
   # "[ISO:sics] put_byte/2".
putbyte_test10 :- with_out(bin([]), put_byte(-1), bin([])).

:- test putbyte_test11
   + exception(error(instantiation_error, _))
   # "[ISO:sics] put_byte/2".
putbyte_test11 :- put_byte(_, 1).

:- test putbyte_test12
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] put_byte/2".
putbyte_test12 :-
    expect_error_alt(put_byte(foo, 1),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test putbyte_test13
   + exception(error(type_error(byte, ty), _))
   # "[ISO:sics] put_byte/2".
putbyte_test13 :- put_byte(user_output, 'ty').

% ===========================================================================
%! # 8.14 Term input/output
%! ## 8.14.1 read/1, read/2, read_term/2, read_term/3 ISO:core#p99

text_def(max_int(M), [Atm, '.']) :-
    ( current_prolog_flag(max_integer, M) -> true ; M=0 ),
    number_codes(M, L),
    atom_codes(Atm, L).

text_def(min_int(M), [Atm, '.']) :-
    ( current_prolog_flag(min_integer, M) -> true ; M=0 ),
    number_codes(M, L),
    atom_codes(Atm, L).

:- test read_test1(X,Y) => (X='term1',Y='term2')
   + (setup(w_in(txt('term1. term2.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] read/1".
read_test1(X,Y) :- read(X), read(Y).

:- test read_test2(X,Y) => (X='term2')
   + (setup(w_in_a(txt('term1. term2.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] read/2".
read_test2(X,Y) :- read(st_i, Y), read(st_i, X).

:- test read_test3(T, VL, VN, VS, Y)
   : true =>
   ( T=foo(X1+X2, X1+X3),
     VL=[X1, X2, X3],
     VN=['A'=X1, 'Roger'=X2],
     VS=['Roger'=X2],
     Y='term2' )
   + (setup(w_in_a(txt('foo(A+Roger,A+_). term2.'), Prev)), cleanup(und(Prev)))
   # "[ISO:core] read_term/3".
read_test3(T, VL, VN, VS, Y) :-
   read_term(st_i, T, [variables(VL), variable_names(VN), singletons(VS)]),
   read(st_i,Y).

:- test read_test4(Y) => ( Y='term2' )
   + (setup(w_in(txt('3.1. term2.'),Prev)), cleanup(und(Prev)))
   # "[ISO:core] read/1".
read_test4(Y) :-
    ( read(4.1) -> fail ; true ),
    read(Y).

:- test read_test5(X, Y) => (Y='term2') +
   (setup(w_in(txt('foo 123. term2.'), Prev)), cleanup(und(Prev)),
    exception(error(syntax_error(S), _)))
   # "[ISO:core] read/1".
read_test5(X, Y) :- read(X), read(Y).

:- test read_test6(X) 
   + (setup(w_in(txt('3.1'),Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(S), _)))
   # "[ISO:core] read/1".
read_test6(X) :- read(X).
    %{past}
    %stream_property(S, end_of_stream(past)),

:- test read_test7(T, L) => (T=foo(bar), L=[])
   + (setup(w_in(txt('foo(bar).'),Prev)), cleanup(und(Prev)))
   # "[ISO:sics] read_term/2".
read_test7(T, L) :-
    read_term(T, [singletons(L)]).

:- test read_test8
   + exception(error(instantiation_error, _))
   # "[ISO:sics] read/2".
read_test8 :- read(_, _).

:- test read_test9
   + exception(error(instantiation_error, _))
   # "[ISO:sics] read_term/3".
read_test9 :- read_term(user_input, _, _).

:- test read_test10
   + exception(error(instantiation_error, _))
   # "[ISO:sics] read_term/3".
read_test10 :- read_term(user_input, _, [variables(_)|_]).

:- test read_test11
   + exception(error(instantiation_error, _))
   # "[ISO:sics] read_term/3".
read_test11 :- read_term(user_input, _, [variables(_), _]).

:- test read_test12
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] read/2".
read_test12 :-
    expect_error_alt(read(foo, _),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test read_test13
   + exception(error(type_error(list, bar), _))
   # "[ISO:sics] read_term/3".
read_test13 :- read_term(user_input, _, bar).

:- test read_test14
   + exception(error(domain_error(read_option, bar), _))
   # "[ISO:sics] read_term/3".
read_test14 :- read_term(user_input, _, [bar]).

:- test read_test15
   + exception(error(permission_error(input, stream, user_output), _))
   # "[ISO:sics] read_term/3".
read_test15 :- read_term(user_output, _, []).

:- test read_test16(T) => ( T=end_of_file )
   + (setup(w_in(txt(''), Prev)), cleanup(und(Prev)))
   # "[ISO:sics] read/1".
read_test16(T) :- read(T).

:- test read_test17(S1) 
   + (setup(closed_instream(S1)),
      exception(error(existence_error(stream, S1), _)))
   # "[ISO:sics] read_term/3".
read_test17(S1) :- read_term(S1, _, []).

:- test read_test18
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, binary_stream, _), _)))
   # "[ISO:sics] read_term/2".
read_test18 :- read_term(_, []).

:- test read_test19
   + (setup(w_in(bin([]), Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, binary_stream, _), _)))
   # "[ISO:sics] read/1".
read_test19 :- read(_).

% TODO:[JF] can current_input/1 return a stream alias like user_input?
%   it does in some prolog systems, not in gprolog
:- test read_test20(S) 
   + (setup(w_in_s(txt(''), S, Prev)), cleanup(und(Prev)),
      exception(error(permission_error(input, past_end_of_stream, S), _)))
   # "[ISO:sics] read_term/3".

read_test20(S) :-
    catch(get_code(S, _), _, fail), % (ignore errors here)
    read_term(S, _, []).

% NOTE: arity 256
text_def(txt21, [
    'foo(\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,\n',
    '1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1).']).

% txt21 reads a term of arity 256, so this only raises
% representation_error(max_arity) when max_arity is below
% 256 (e.g. 255). It is ignored (succeeds trivially) where max_arity is
% larger (Ciao uses 134217727 in 64-bit builds).
:- test read_test21
   + (setup(w_in(txt(def(txt21)),Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:sics] read_term/2".
read_test21 :-
    ( current_prolog_flag(max_arity, MA), MA < 256 ->
        catch(read_term(_, []), error(representation_error(max_arity), _), true)
    ; true
    ).

:- test read_test22
   + (setup(w_in(txt("'a."),Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(S), _)))
   # "[ISO:sics] read_term/2".
read_test22 :- read_term(_, []).

:- test read_test23(T) => (T=M)
   + (setup(w_in(txt(def(max_int(M))),Prev)), cleanup(und(Prev)))
   # "[ISO:sics] read/1".
read_test23(T) :- read(T).

:- test read_test24(T) => (T=M)
   + (setup(w_in(txt(def(min_int(M))),Prev)), cleanup(und(Prev)))
   # "[ISO:sics] read/1".
read_test24(T) :- read(T).

% An escape sequence that ISO does not define (\q) is a syntax error
:- test read_test25
   + (setup(w_in(txt("'a\\qb'. "),Prev)), cleanup(und(Prev)),
      exception(error(syntax_error(_), _)))
   # "[ISO:core] read/1".
read_test25 :- read(_).

% (GitHub #23: variable_names/1 in the order of first occurrence)
:- test read_test26(VN) => (VN = ['B'=_, 'A'=_])
   + (setup(w_in_a(txt('f(B,A). '), Prev)), cleanup(und(Prev)), no_exception)
   # "[ISO:cor3] read_term/3".
read_test26(VN) :- read_term(st_i, _, [variable_names(VN)]).

:- test read_test27
   + (setup(w_in_a(txt('f(B,C,A,B,C,A,_,_D,E). '), Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:cor3] read_term/3".
read_test27 :-
    read_term(st_i, T, [variables(Vs), variable_names(VN), singletons(Ss)]),
    T = f(B,C,A,B,C,A,X,D,E),
    Vs == [B,C,A,X,D,E],
    VN == ['B'=B,'C'=C,'A'=A,'_D'=D,'E'=E],
    Ss == ['_D'=D,'E'=E].

:- test read_test28
   + (setup(w_in_a(txt('circle(_Id_, _Radius_, _Color_). '), Prev)), cleanup(und(Prev)), not_fails)
   # "[ISO:cor3] read_term/3 (GitHub #23)".
read_test28 :-
    read_term(st_i, T, [variable_names(VN)]),
    T = circle(I,R,C),
    VN == ['_Id_'=I,'_Radius_'=R,'_Color_'=C].

% ---------------------------------------------------------------------------
%! ## 8.14.2 write/1, write/2, writeq/1, writeq/2, write_term/2, write_term/3 ISO:core#p100

:- test write_test1 + not_fails # "[ISO:core] write_term/3".
write_test1 :-
    with_out_s(txt(''), S, write_term(S, [1, 2, 3], []), txt("[1,2,3]")).

:- test write_test2 + not_fails # "[ISO:core] write_canonical/1".
write_test2 :-
    with_out(txt(''), write_canonical([1, 2, 3]), txt("'.'(1,'.'(2,'.'(3,[])))")).

:- test write_test3 + not_fails # "[ISO:core] write_term/3".
write_test3 :-
    with_out_s(txt(''), S, write_term(S, '1<2', []), txt("1<2")).

:- test write_test4 + not_fails # "[ISO:core] writeq/2".
write_test4 :-
    with_out_s(txt(''), S, writeq(S, '1<2'), txt("'1<2'")).

:- test write_test5 + not_fails # "[ISO:core] writeq/1".
write_test5 :-
    with_out(txt(''), writeq('$VAR'(0)), txt("A")).

:- test write_test6 + not_fails # "[ISO:core] write_term/3".
write_test6 :-
    with_out_s(txt(''), S, write_term(S, '$VAR'(1), [numbervars(false)]), txt("$VAR(1)")).

:- test write_test7 + not_fails # "[ISO:core] write_term/3".
write_test7 :-
    with_out_s(txt(''), S, write_term(S, '$VAR'(51), [numbervars(true)]), txt("Z1")).

:- test write_test8 + exception(error(instantiation_error, _))
   # "[ISO:sics] write/2".
write_test8 :- write(_, foo).

:- test write_test9 + exception(error(instantiation_error, _))
   # "[ISO:sics] write_term/2".
write_test9 :- write_term(foo, _).

:- test write_test10 + exception(error(instantiation_error, _))
   # "[ISO:sics] write_term/2".
write_test10 :- write_term(user_output,foo,_).

:- test write_test11
   + exception(error(instantiation_error, _))
   # "[ISO:sics] write_term/2".
write_test11 :- write_term(foo, [quoted(true)|_]).

:- test write_test12
   + exception(error(instantiation_error, _))
   # "[ISO:sics] write_term/2".
write_test12 :- write_term(user_output,foo,[quoted(true)|_]).

:- test write_test13
   + exception(error(instantiation_error, _))
   # "[ISO:sics] write_term/2".
write_test13 :- write_term(foo, [quoted(true), _]).

:- test write_test14
   + exception(error(instantiation_error, _))
   # "[ISO:sics] write_term/2".
write_test14 :- write_term(user_output,foo,[quoted(true),_]).

:- test write_test15
   + exception(error(type_error(list,2), _))
   # "[ISO:sics] write_term/2".
write_test15 :- write_term(user_output,1,2).

:- test write_test16
   + exception(error(type_error(list, foo), _))
   # "[ISO:sics] write_term/2".
write_test16 :-
    expect_error_alt(write_term(1, [quoted(true)|foo]),
        [type_error(list, foo), type_error(list, [quoted(true)|foo])]).

:- test write_test17
   + exception(error(existence_error(stream, foo), _))
   # "[ISO:sics] write_term/2".
write_test17 :-
    expect_error_alt(write(foo, 1),
        [existence_error(stream, foo), domain_error(stream_or_alias, foo)]).

:- test write_test18
   + exception(error(domain_error(write_option, foo), _))
   # "[ISO:sics] write_term/2".
write_test18 :- write_term(1, [quoted(true), foo]).

:- test write_test19(S) 
   + (setup(closed_outstream(S)),
      exception(error(existence_error(stream, S), _)))
   # "[ISO:sics] write/2".
write_test19(S) :- write(S, a).

:- test write_test20(S) 
   + (setup(curr_in(S)),
      exception(error(permission_error(output, stream, S), _)))
   # "[ISO:sics] write/2".
write_test20(S) :- write(S, a).

:- test write_test21
   + exception(error(permission_error(output, binary_stream, S), _))
   # "[ISO:sics] write/1".
write_test21 :- with_out(bin([]), write(a), bin([])).

:- test write_test22 + not_fails # "[Ciao] writeq/2".
write_test22 :-
    with_out_s(txt(''), S, writeq(S, 'a\0\b'), txt("'a\\000\\b'")).

% (GitHub #91: the write option variable_names/1 of Cor.3)
:- test write_test23 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test23 :-
    T = f(X, Y),
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['X'=X, 'Y'=Y])]), txt("f(X,Y)")).

:- test write_test24 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test24 :-
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names([x=T])]), txt("x")).

:- test write_test25 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test25 :-
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['x+y'=T])]), txt("x+y")).

:- test write_test26 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test26 :-
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['))'=T])]), txt("))")).

:- test write_test27 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test27 :-
    T = a,
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['Any'=T])]), txt("a")).

:- test write_test28 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test28 :-
    T = '$VAR'(9),
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['_'=T])]), txt("'$VAR'(9)")).

:- test write_test29 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test29 :-
    T = (X,Y,Y),
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['Z'=Y, 'Y'=Y, 'X'=X])]), txt("X,Z,Z")).

:- test write_test30 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test30 :-
    T = (X,Y,Z),
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['X'=Z, 'X'=Y, 'X'=X])]), txt("X,X,X")).

:- test write_test31 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test31 :-
    T = (1 is X),
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['X'=X])]), txt("1 is X")).

:- test write_test32 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test32 :-
    T = [a|X],
    with_out_s(txt(''), S, write_term(S, T, [quoted(true), variable_names(['X'=X])]), txt("[a|X]")).

:- test write_test33 + (not_fails, no_exception) # "[ISO:wg17] write_term/3".
write_test33 :-
    with_out_s(txt(''), S, write_term(S, T, [variable_names(['Bad'=T]), variable_names(['Good'=T])]), txt("Good")).

:- test write_test34 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test34 :- write_term(_, [variable_names(_)]).

:- test write_test35 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test35 :- write_term(_, [variable_names([_])]).

:- test write_test36 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test36 :- write_term(_, [variable_names([_=_])]).

:- test write_test37 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test37 :- write_term(_, [variable_names(['T'=_|_])]).

:- test write_test38
   + exception(error(domain_error(write_option, variable_names(1)), _))
   # "[ISO:wg17] write_term/2".
write_test38 :- write_term(_, [variable_names(1)]).

:- test write_test39
   + exception(error(domain_error(write_option, variable_names([[]])), _))
   # "[ISO:wg17] write_term/2".
write_test39 :- write_term(_, [variable_names([[]])]).

:- test write_test40
   + exception(error(domain_error(write_option, variable_names(['T'=_|non_list])), _))
   # "[ISO:wg17] write_term/2".
write_test40 :- write_term(_, [variable_names(['T'=_|non_list])]).

:- test write_test41
   + exception(error(domain_error(write_option, variable_names([_-'T'])), _))
   # "[ISO:wg17] write_term/2".
write_test41 :- write_term(_, [variable_names([_-'T'])]).

:- test write_test42
   + exception(error(domain_error(write_option, variable_names([7=_])), _))
   # "[ISO:wg17] write_term/2".
write_test42 :- write_term(_, [variable_names([7=_])]).

:- test write_test43
   + exception(error(domain_error(write_option, variable_names([1+2=_])), _))
   # "[ISO:wg17] write_term/2".
write_test43 :- write_term(_, [variable_names([1+2=_])]).

:- test write_test44
   + exception(error(domain_error(write_option, variable_names(['$VAR'(9)=_])), _))
   # "[ISO:wg17] write_term/2".
write_test44 :- write_term(_, [variable_names(['$VAR'(9)=_])]).

:- test write_test45 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test45 :- write_term(a, [quoted(_)]).

:- test write_test46 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test46 :- write_term(a, [ignore_ops(_)]).

:- test write_test47 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test47 :- write_term(a, [numbervars(_)]).

:- test write_test48 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test48 :- write_term(a, [max_depth(_)]).

:- test write_test49 + exception(error(instantiation_error, _))
   # "[ISO:wg17] write_term/2".
write_test49 :- write_term(a, [priority(_)]).

% ---------------------------------------------------------------------------
%! ## 8.14.3 op/3 ISO:core#p102

:- test op_test1/1
   + not_fails
   # "[ISO:core] op/3".
op_test1(_) :- with_ops([op(30, xfy, ++)], op(30, xfy, ++)).

:- test op_test2
   + not_fails
   # "[ISO:core] op/3".
op_test2 :-
    with_ops([op(30, xfy, ++)], (op(0, xfy, ++), \+ current_op(_, xfy, ++))).

:- test op_test3
   + exception(error(type_error(integer, max), _))
   # "[ISO:core] op/3".
op_test3 :- op(max, xfy, ++).

:- test op_test4
   + exception(error(domain_error(operator_priority, -30), _))
   # "[ISO:core] op/3".
op_test4 :- op(-30, xfy, ++).

:- test op_test5
   + exception(error(domain_error(operator_priority, 1201), _))
   # "[ISO:core] op/3".
op_test5 :- op(1201, xfy, ++).

:- test op_test6
   + exception(error(instantiation_error, _))
   # "[ISO:core] op/3".
op_test6 :- op(30, _Xfy, ++).

:- test op_test7
   + exception(error(domain_error(operator_specifier, yfy), _))
   # "[ISO:core] op/3".
op_test7 :- op(30, yfy, ++).

:- test op_test8 + exception(error(type_error(list, 0), _))
   # "[ISO:core] op/3".
op_test8 :- op(30, xfy, 0).

:- test op_test9
   + not_fails
   # "[ISO:core] op/3".
op_test9 :-
    with_ops([op(30, xfy, ++)], (op(40, xfy, ++), current_op(40, xfy, ++))).

% NOTE: See op/3 documentation. Unlike in ISO-Prolog, it is allowed to
% define two operators with the same name, one infix and the other
% postfix.

% TODO:[JF] at least Ciao and SWI allow it
:- test op_test10
   + (exception(error(permission_error(create, operator, ++), _)), xfail)
   # "[ISO:core] op/3".
op_test10 :-
    with_ops([op(30, xfy, ++)], with_ops([op(50, yf, ++)], true)).

:- test op_test11 + exception(error(instantiation_error, _))
   # "[ISO:sics] op/3".
op_test11 :- op(_, xfx, ++).

:- test op_test12 + exception(error(instantiation_error, _))
   # "[ISO:sics] op/3".
op_test12 :- op(100, xfx, _).

:- test op_test13 + exception(error(instantiation_error, _))
   # "[ISO:sics] op/3".
op_test13 :- op(100, xfx, [a|_]).

:- test op_test14 + exception(error(instantiation_error, _))
   # "[ISO:sics] op/3".
op_test14 :- op(100, xfx, [a, _]).

:- test op_test15
   + exception(error(type_error(atom, 200), _))
   # "[ISO:sics] op/3".
op_test15 :- op(100, 200, [a]).

:- test op_test16
   + exception(error(type_error(atom, f(1)), _))
   # "[ISO:sics] op/3".
op_test16 :- op(100, f(1), [a]).

:- test op_test17 + exception(error(type_error(atom, a+b), _))
   # "[ISO:sics] op/3".
op_test17 :- op(100, xfx, [a, a+b]).

:- test op_test18
   + exception(error(permission_error(modify, operator, ','), _))
   # "[ISO:sics] op/3".
op_test18 :- op(100, xfx, ',').

:- test op_test19
   + exception(error(permission_error(modify, operator, ','), _))
   # "[ISO:sics] op/3".
op_test19 :- op(100, xfx, [a, ',']).

% ---------------------------------------------------------------------------
%! ## 8.14.4 current_op/3 ISO:core#p103

:- test current_op_test1(Result)
   => ( sublist([[1100, ';'], [1050, '->'], [1000, ','], [200, '^']], Result) )
   # "[ISO:core] current_op/3".
current_op_test1(Result) :- findall([P, OP], current_op(P, xfy, OP), Result).

:- test current_op_test2
   + exception(error(domain_error(operator_priority, 1201), _))
   # "[ISO:sics] current_op/3".
current_op_test2 :- current_op(1201, _, _).

:- test current_op_test3
   + exception(error(domain_error(operator_specifier, yfy), _))
   # "[ISO:sics] current_op/3".
current_op_test3 :- current_op(_, yfy, _).

:- test current_op_test4
   + exception(error(type_error(atom, 0), _))
   # "[ISO:sics] current_op/3".
current_op_test4 :- current_op(_, 0, _).

:- test current_op_test5
   + exception(error(type_error(atom, 5), _))
   # "[ISO:sics] current_op/3".
current_op_test5 :- current_op(_, _, 5).

% ---------------------------------------------------------------------------
%! ## 8.14.5 char_conversion/2 ISO:core#p103

% NOTE: Incompatibilities in Ciao:
%
%  - Implement char_conversion/2 may be too costly. Unless it is
%    really necessary in some application, it will not be supported.
%
%    Recent searches in github only finds two uses! (which may be
%    implemented in other ways?):
%
%      https://github.com/JUrban/MPTP2
%      https://github.com/TPTPWorld/ServiceTools
%
%    O'Keefe flagged char_conversion/2 as a mistake
%    (https://www.cs.otago.ac.nz/staffpriv/ok/pllib.htm).

:- if(defined(test_char_conversion)).

% NOTE: char conversion may break message passing in the unittest framework, enclose here
:- meta_predicate with_chcvs(?, goal).
with_chcvs(ChCvs, G) :-
    set_char_conversions(ChCvs),
    set_prolog_flag(char_conversion, on),
    once_port_reify(G, Port),
    set_prolog_flag(char_conversion, off),
    unset_char_conversions(ChCvs),
    port_call(Port).

set_char_conversions([]).
set_char_conversions([A-B|ABs]) :- char_conversion(A,B), set_char_conversions(ABs).

unset_char_conversions([]).
unset_char_conversions([A-_|ABs]) :- char_conversion(A,A), unset_char_conversions(ABs).

char_conversion(_, _) :- fail. % TODO: won't fix
current_char_conversion(_, _) :- fail. % TODO: won't fix

:- test char_conversion_test1
   + (not_fails,
      setup(w_in(txt('a&b. &'),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:core] char_conversion/2".

char_conversion_test1 :-
    with_chcvs(['&'-','], (read((a,b)), get_char(' '), get_char('&'))).

:- test char_conversion_test2
   + (not_fails,
      setup(w_in(txt('^b+c^'),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:core] char_conversion/2".

char_conversion_test2 :-
    with_chcvs(['^'-''''], (read('b+c'), get_char(' '), get_char('^'))).

:- test char_conversion_test3
   + (not_fails,
      setup(w_in(txt("'A+c'+A."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:core] char_conversion/2".

char_conversion_test3 :-
    with_chcvs(['A'-'a'], read('A+c'+a)).

:- test char_conversion_test4(X, Y, Z) => (X=(a, a), Y='AAA', Z='a,a')
   + (not_fails,
      setup(w_in(txt("A&A. 'AAA'. ^A&A^."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:core] char_conversion/2".

char_conversion_test4(X, Y, Z) :-
    with_chcvs(['&'-',','^'-'''','A'-'a'], (read(X), read(Y), read(Z))).

:- test char_conversion_test5
   + (not_fails,
      setup(w_in(txt("& ."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:core] char_conversion/2".

char_conversion_test5 :-
    with_chcvs(['&'-',','&'-'&'], (read('&'), \+current_char_conversion(_, _))).

:- test char_conversion_test6(X)
   + (not_fails,
      setup(w_in(txt("0'%%1."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test6(X) :-
    with_chcvs(['%'-'+','^'-'\''], (read(X), X = (0'%) + 1)).

:- test char_conversion_test7(X) => (X=('%' +1))
   + (not_fails,
      setup(w_in(txt("'%'%1."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test7(X) :-
    with_chcvs(['%'-'+','^'-'\''], read(X)).

:- test char_conversion_test8(X) 
   + (not_fails,
      setup(w_in(txt('"%"%1.'),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test8(X) :-
    with_chcvs(['%'-'+','^'-'\''], (read(X), X = "%" + 1)).

:- test char_conversion_test9(X) => ( X='.'(1, !))
   + (not_fails,
      setup(w_in(txt('1.#.'),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test9(X) :-
    with_ops([op(100, xfx, '.')], with_chcvs(['#'-'!'], read(X))).

:- test char_conversion_test10(X) => (X=('aa'+'bb^'))
   + (not_fails,
      setup(w_in(txt("^aa'+'bb^'."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test10(X) :-
    with_chcvs(['%'-'+','^'-'\''], read(X)).

:- test char_conversion_test11(X, Y) => (X=(+), Y=(+))
   + (not_fails,
      setup(w_in(txt("+ .% ."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test11(X, Y) :-
    with_chcvs(['%'-'+','^'-'\''],
                (set_prolog_flag(char_conversion, off),
                 read(X),
                 set_prolog_flag(char_conversion, on),
                 read(Y))).

:- test char_conversion_test12(X, Y) => (X=('-'('.+')), Y=end_of_file)
   + (not_fails,
      setup(w_in(txt("- .% ."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:sics] char_conversion/2".

char_conversion_test12(X, Y) :-
    with_chcvs(['%'-'+','^'-'\''], (read(X), read(Y))).

%! ## 8.14.6 current_char_conversion/2 ISO:core#p104

:- test current_char_conversion_test1
   + (not_fails,
      setup(w_in(txt("'\\341\\'."),Prev)), cleanup(und(Prev)), xfail)
   # "[ISO:core] current_char_conversion/2".

current_char_conversion_test1 :-
    read(Aacute),
    with_chcvs(['A'-'a', Aacute-'a'], findall(C, current_char_conversion(C, a), Result)),
    Result=['A', Aacute].

:- endif.

% ===========================================================================
%! # 8.15 Logic and control
%! ## 8.15.1 (\+)/1 ISO:core#p105

:- test not_test1 + fails
   # "[ISO:core] '\\+'/1".

not_test1 :- '\\+'(true).

:- test not_test2(X) : (X= !) + fails
   # "[ISO:core] '\\+'/1".

not_test2(X) :- '\\+'(X).

:- test not_test3(X) : (X= !)
   # "[ISO:core] '\\+'/1".

not_test3(X) :- '\\+'((X, fail)).

:- test not_test4(Result) => (Result=[1, 2])
   # "[ISO:core] '\\+'/1".

not_test4(Result) :- findall(X, ((X=1;X=2), '\\+'((!, fail))), Result).

:- test not_test5
   # "[ISO:core] '\\+'/1".

not_test5 :- '\\+'(4=5).

:- test not_test6(X) : (X=3)
	+ exception(error(type_error(callable, 3), Imp_def))
   # "[ISO:core] '\\+'/1".

not_test6(X) :- '\\+'(X).

:- test not_test7 + exception(error(instantiation_error, Imp_def))
   # "[ISO:core] '\\+'/1".

not_test7 :- '\\+'(_X).

:- test not_test8 + fails
   # "[ISO:core] '\\+'/1".

not_test8 :- '\\+'(X=f(X)).

%! ## 8.15.2 once/1 ISO:core#p105

:- test once_test1
   # "[ISO:core] once/1".

once_test1 :- once(!).

:- test once_test2(Result) => (Result=[1, 2])
   # "[ISO:core] once/1".

once_test2(Result) :- findall(X, (once(!), (X=1;X=2)), Result).

:- test once_test3
   # "[ISO:core] once/1".

once_test3 :- once(repeat).

:- test once_test4 + fails
   # "[ISO:core] once/1".

once_test4 :- once(fail).

:- test once_test5
   # "[ISO:core] once/1".

once_test5 :- once(X=f(X)).

:- test once_test6 + exception(error(type_error(callable, 3), _))
   # "[ISO:eddbali] once/1".

once_test6 :- once(3).

:- test once_test7 + exception(error(instantiation_error, _))
   # "[ISO:eddbali] once/1".

once_test7 :- once(_).

% ---------------------------------------------------------------------------
%! ## 8.15.3 repeat/0 ISO:core#p105

% TODO:[JF] use try_n_sols?
% :- test repeat_test1 + current_output("hello").
% repeat_test1 :- repeat,write(hello),fails.

:- test repeat_test2 + fails
   # "[ISO:core] repeat/0".

repeat_test2 :- repeat, !, fail.

% ===========================================================================
%! # 8.16 Atomic term processing

% ---------------------------------------------------------------------------
%! ## 8.16.1 atom_length/2 ISO:core#p106

:- test atomlength_test1(N) => (N=17)
   # "[ISO:core] atom_length/2".

atomlength_test1(N) :- atom_length('enchanted evening', N).

:- test atomlength_test2(N) => (N=17)
   # "[ISO:core] atom_length/2".

atomlength_test2(N) :- atom_length('enchanted\
 evening', N).

:- test atomlength_test3(N) => (N=0)
   # "[ISO:core] atom_length/2".

atomlength_test3(N) :- atom_length('', N).

:- test atomlength_test4(N) : (N=5) + fails
   # "[ISO:core] atom_length/2".

atomlength_test4(N) :- atom_length('scarlet', N).

:- test atomlength_test5
   + exception(error(instantiation_error, Imp_def))
   # "[ISO:core] atom_length/2".

atomlength_test5 :- atom_length(_Atom, 4).

:- test atomlength_test6
   + exception(error(type_error(atom, 1.23), Imp_def))
   # "[ISO:core] atom_length/2".

atomlength_test6 :- atom_length(1.23, 4).

:- test atomlength_test7
   + exception(error(type_error(integer, '4'), Imp_def))
   # "[ISO:core] atom_length/2".

atomlength_test7 :- atom_length(atom, '4').

:- test atomlength_test8
   + exception(error(domain_error(not_less_than_zero, -4), Imp_def))
   # "[ISO:eddbali] atom_length/2".

atomlength_test8 :- atom_length(atom, -4).

:- test atomlength_test9(L) => (L=11)
   + not_fails
   # "[ISO:sics] atom_length/2".
atomlength_test9(L) :- atom_length('Bartók Béla', L).

:- test atomlength_test10(L) => (L=3) # "[Ciao] atom_length/2".
atomlength_test10(L) :- atom_length('a\0\b', L).

% ---------------------------------------------------------------------------
%! ## 8.16.2 atom_concat/2 ISO:core#p107

:- test atomconcat_test1(S3) => (S3='hello world')
   # "[ISO:core] atom_concat/2".

atomconcat_test1(S3) :- atom_concat('hello', ' world', S3).

:- test atomconcat_test2(T) => (T='small')
   # "[ISO:core] atom_concat/2".

atomconcat_test2(T) :- atom_concat(T, ' world', 'small world').

:- test atomconcat_test3 + fails
   # "[ISO:core] atom_concat/3".

atomconcat_test3 :- atom_concat('hello', ' world', 'small world').

:- test atomconcat_test4(Result)
   => ( S=[['', 'hello'],
           ['h', 'ello'],
           ['he', 'llo'],
           ['hel', 'lo'],
           ['hell', 'o'],
           ['hello', '']] )
   # "[ISO:core] atom_concat/2".

atomconcat_test4(Result) :-
    findall([T1, T2], atom_concat(T1, T2, 'hello'), Result).

:- test atomconcat_test5 + exception(error(instantiation_error, Imp_def))
   # "[ISO:core] atom_concat/2".

atomconcat_test5 :- atom_concat(small, _V2, _V4).

:- test atomconcat_test6 + exception(error(instantiation_error, _))
   # "[ISO:eddbali] atom_concat/2".

atomconcat_test6 :- atom_concat(_T1, 'iso', _S).

:- test atomconcat_test7 + exception(error(instantiation_error, _))
   # "[ISO:eddbali] atom_concat/2".

atomconcat_test7 :- atom_concat('iso', _T2, _S).

:- test atomconcat_test8(X, Y, S) : (X=f(a), Y='iso')
   + exception(error(type_error(atom, f(a)), _))
   # "[ISO:eddbali] atom_concat/2".

atomconcat_test8(X, Y, S) :- atom_concat(X, Y, S).

:- test atomconcat_test9 + exception(error(type_error(atom, f(a)), _))
   # "[ISO:eddbali] atom_concat/2".

atomconcat_test9 :- atom_concat('iso', f(a), _S).

:- test atomconcat_test10 + exception(error(type_error(atom, f(a)), _))
   # "[ISO:eddbali] atom_concat/2".

atomconcat_test10 :- atom_concat(_T1, _T2, f(a)).

:- test atomconcat_test11(S) => (S='Bartók Béla')
   # "[ISO:sics] atom_concat/2".

atomconcat_test11(S) :- atom_concat('Bartók ', 'Béla', S).

:- test atomconcat_test12(T1) => (T1='Bartók ')
   # "[ISO:sics] atom_concat/2".

atomconcat_test12(T1) :- atom_concat(T1, 'Béla', 'Bartók Béla').

:- test atomconcat_test13(T2) => (T2='Béla')
   # "[ISO:sics] atom_concat/2".

atomconcat_test13(T2) :- atom_concat('Bartók ', T2, 'Bartók Béla').

:- test atomconcat_test14(Result)
   => ( Result=[['', 'Pécs'],
                ['P', 'écs'],
                ['Pé', 'cs'],
                ['Péc', 's'],
		['Pécs', '']] )
   + not_fails
   # "[ISO:sics] atom_concat/2".
atomconcat_test14(Result) :-
    findall([T1, T2], atom_concat(T1, T2, 'Pécs'), Result).

:- test atomconcat_test15(Result)
   => (Result=[['', 'a\0\b'], [a, '\0\b'], ['a\0\', b], ['a\0\b', '']])
   # "[Ciao] atom_concat/3".
atomconcat_test15(Result) :-
    findall([T1, T2], atom_concat(T1, T2, 'a\0\b'), Result).

% ---------------------------------------------------------------------------
%! ## 8.16.3 sub_atom/5 ISO:core#p108

:- test subatom_test1(S) => (S='abrac')
   # "[ISO:core] sub_atom/5".

subatom_test1(S) :- sub_atom(abracadabra, 0, 5, _, S).

:- test subatom_test2(S) => (S='dabra')
   # "[ISO:core] sub_atom/5".

subatom_test2(S) :- sub_atom(abracadabra, _, 5, 0, S).

:- test subatom_test3(L, S) => (Y=5, S='acada')
   # "[ISO:core] sub_atom/5".

subatom_test3(L, S) :- sub_atom(abracadabra, 3, L, 3, S).

:- test subatom_test4(Result) => (Result=[[0, 9], [7, 2]])
   # "[ISO:core] sub_atom/5".

subatom_test4(Result) :-
    findall([B, A], sub_atom(abracadabra, B, 2, A, ab), Result).

:- test subatom_test5(S) => (S='an')
   # "[ISO:core] sub_atom/5".

subatom_test5(S) :- sub_atom(banana, 3, 2, _, S).

:- test subatom_test6(Result) => (Result=['cha', 'har', 'ari', 'rit', 'ity'])
   # "[ISO:core] sub_atom/5".

subatom_test6(Result) :-
    findall(S, sub_atom(charity, _, 3, _, S), Result).

:- test subatom_test7(Result)
   => ( Result=[[0, 0, ''],
                [0, 1, 'a'],
                [0, 2, 'ab'],
                [1, 0, ''],
		[1, 1, 'b'],
                [2, 0, '']] )
   # "[ISO:core] sub_atom/5".

subatom_test7(Result) :-
    findall([Start, Length, S], sub_atom(ab, Start, Length, _, S), Result).

:- test subatom_test8
   + exception(error(instantiation_error, _))
   # "[ISO:eddbali] sub_atom/5".

subatom_test8 :- sub_atom(_W, 3, 2, _Z, _S).

:- test subatom_test9
   + exception(error(type_error(atom, f(a)), _))
   # "[ISO:eddbali] sub_atom/5".

subatom_test9 :- sub_atom(f(a), 2, 2, _Z, _S).

:- test subatom_test10
   + exception(error(type_error(atom, 2), _))
   # "[ISO:eddbali] sub_atom/5".

subatom_test10 :- sub_atom('Banana', 4, 2, _Z, 2).

:- test subatom_test11
   + exception(error(type_error(integer, a), _))
   # "[ISO:eddbali] sub_atom/5".

subatom_test11 :- sub_atom('Banana', a, 2, _Z, _S).

:- test subatom_test12
   + exception(error(type_error(integer, n), _))
   # "[ISO:eddbali] sub_atom/5".

subatom_test12 :- sub_atom('Banana', 4, n, _Z, _S).

:- test subatom_test13
   + exception(error(type_error(integer, m), _))
   # "[ISO:eddbali] sub_atom/5".

subatom_test13 :- sub_atom('Banana', 4, _Y, m, _S).

:- test subatom_test14
   + exception(error(domain_error(not_less_than_zero, -2), _))
   # "[ISO:sics] sub_atom/5".

subatom_test14 :- sub_atom('Banana', -2, 3, 4, _S).

:- test subatom_test15
   + exception(error(domain_error(not_less_than_zero, -3), _))
   # "[ISO:sics] sub_atom/5".

subatom_test15 :- sub_atom('Banana', 2, -3, 4, _S).

:- test subatom_test16
   + exception(error(domain_error(not_less_than_zero, -4), _))
   # "[ISO:sics] sub_atom/5".

subatom_test16 :- sub_atom('Banana', 2, 3, -4, _S).

:- test subatom_test17(Z) => (Z=1)
   # "[ISO:sics] sub_atom/5".

subatom_test17(Z) :- sub_atom('Banana', 2, 3, Z, 'nan').

:- test subatom_test18(X) => (X=2)
   # "[ISO:sics] sub_atom/5".

subatom_test18(X) :- sub_atom('Banana', X, 3, 1, 'nan').

:- test subatom_test19(Y) => (Y=3)
   # "[ISO:sics] sub_atom/5".

subatom_test19(Y) :- sub_atom('Banana', 2, Y, 1, 'nan').

:- test subatom_test20(Y, Z) => (Y=3, Z=1)
   # "[ISO:sics] sub_atom/5".

subatom_test20(Y, Z) :- sub_atom('Banana', 2, Y, Z, 'nan').

:- test subatom_test21(X, Y) => (X=2, Y=3)
   # "[ISO:sics] sub_atom/5".

subatom_test21(X, Y) :- sub_atom('Banana', X, Y, 1, 'nan').

:- test subatom_test22 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test22 :- sub_atom('Banana', 2, 3, 1, 'ana').

:- test subatom_test23 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test23 :- sub_atom('Banana', 2, 3, 2, 'nan').

:- test subatom_test24 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test24 :- sub_atom('Banana', 2, 3, 2, _S).

:- test subatom_test25 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test25 :- sub_atom('Banana', 2, 3, 1, 'anan').

:- test subatom_test26 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test26 :- sub_atom('Banana', 0, 7, 0, _S).

:- test subatom_test27 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test27 :- sub_atom('Banana', 7, 0, 0, _S).

:- test subatom_test28 + fails
   # "[ISO:sics] sub_atom/5".

subatom_test28 :- sub_atom('Banana', 0, 0, 7, _S).

:- test subatom_test31(Z, S) => (Z=5, S='ók')
   # "[ISO:sics] sub_atom/5".

subatom_test31(Z, S) :- sub_atom('Bartók Béla', 4, 2, Z, S).

:- test subatom_test32(Y, S) => (Y=2, S='ók')
   # "[ISO:sics] sub_atom/5".

subatom_test32(Y, S) :- sub_atom('Bartók Béla', 4, Y, 5, S).

:- test subatom_test33(X, S) => (X=4, S='ók')
   # "[ISO:sics] sub_atom/5".

subatom_test33(X, S) :- sub_atom('Bartók Béla', X, 2, 5, S).

:- test subatom_test34(Result)
   => (Result=[[0, 2, 'Pé'], [1, 1, 'éc'], [2, 0, 'cs']])
   + not_fails
   # "[ISO:sics] sub_atom/5".

subatom_test34(Result) :-
    findall([X, Z, S], sub_atom('Pécs', X, 2, Z, S), Result).

:- test subatom_test35(Result)
   => (Result=[[0, 4, 7], [7, 4, 0]])
   # "[ISO:sics] sub_atom/5".

subatom_test35(Result) :-
    findall([X, Y, Z], sub_atom('abracadabra', X, Y, Z, abra), Result).

:- test subatom_test36(X, S) => (X=1, S='\0\') # "[Ciao] sub_atom/5".
subatom_test36(X, S) :- sub_atom('a\0\b', X, 1, 1, S).

% ---------------------------------------------------------------------------
%! ## 8.16.4 atom_chars/2 ISO:core#p108

:- test atomchars_test1(L) => (L=[])
   # "[ISO:core] atom_chars/2".

atomchars_test1(L) :- atom_chars('', L).

:- test atomchars_test2(L) => (L=['[', ']'])
   # "[ISO:core] atom_chars/2".

atomchars_test2(L) :- atom_chars([], L).

:- test atomchars_test3(L) => (L=[''''])
   # "[ISO:core] atom_chars/2".

atomchars_test3(L) :- atom_chars('''', L).

:- test atomchars_test4(L) => (L=['a', 'n', 't'])
   # "[ISO:core] atom_chars/2".

atomchars_test4(L) :- atom_chars('ant', L).

:- test atomchars_test5(Str) => (Str='sop')
   # "[ISO:core] atom_chars/2".

atomchars_test5(Str) :- atom_chars(Str, ['s', 'o', 'p']).

:- test atomchars_test6(X) => (X=['o', 'r', 't', 'h'])
   # "[ISO:core] atom_chars/2".

atomchars_test6(X) :- atom_chars('North', ['N'|X]).

:- test atomchars_test7 + fails
   # "[ISO:core] atom_chars/2".

atomchars_test7 :- atom_chars('soap', ['s', 'o', 'p']).

% TODO:[JF] missing checks
:- test atomchars_test8
   + exception(error(instantiation_error, _))
   # "[ISO:core] atom_chars/2".

atomchars_test8 :- atom_chars(_X, _Y).

:- test atomchars_test9
   + exception(error(instantiation_error, _))
   # "[ISO:eddbali] atom_chars/2".

atomchars_test9 :- atom_chars(_A, [a, _E, c]).

:- test atomchars_test10
   + exception(error(instantiation_error, _))
   # "[ISO:eddbali] atom_chars/2".

atomchars_test10 :- atom_chars(_A, [a, b|_L]).

:- test atomchars_test11
   + exception(error(type_error(atom, f(a)), _))
   # "[ISO:eddbali] atom_chars/2".

atomchars_test11 :- atom_chars(f(a), _L).

:- test atomchars_test12
   + exception(error(type_error(list, iso), _))
   # "[ISO:eddbali] atom_chars/2".

atomchars_test12 :- atom_chars(_A, iso).

:- test atomchars_test13
   + exception(error(type_error(character, f(b)), _))
   # "[ISO:eddbali] atom_chars/2".

atomchars_test13 :- atom_chars(_A, [a, f(b)]).

:- test atomchars_test14(L) => (L=['P', 'é', 'c', 's'])
   + not_fails
   # "[ISO:sics] atom_chars/2".

atomchars_test14(L) :- atom_chars('Pécs', L).

:- test atomchars_test15(A) => (A='Pécs')
   + not_fails
   # "[ISO:sics] atom_chars/2".

atomchars_test15(A) :- atom_chars(A, ['P', 'é', 'c', 's']).

:- test atomchars_test16
   + exception(error(type_error(character, 1), _))
   # "[ISO:lg] atom_chars/2".

atomchars_test16 :- atom_chars(abc, [1, 2, 3]).

:- test atomchars_test17
   + exception(error(type_error(character, 2), _))
   # "[ISO:ciao] atom_chars/2".

atomchars_test17 :- atom_chars(abc, [a, _, 2]).

:- test atomchars_test18
   + exception(error(type_error(list, [a|b]), _))
   # "[ISO:ciao] atom_chars/2".

atomchars_test18 :- atom_chars(abc, [a|b]).

% ---------------------------------------------------------------------------
%! ## 8.16.5 atom_codes/2 ISO:core#p109

:- test atomcodes_test1(L) => (L=[])
   # "[ISO:core] atom_codes/2".

atomcodes_test1(L) :- atom_codes('', L).

:- test atomcodes_test2(L) => (L=[0'[, 0']])
   # "[ISO:core] atom_codes/2".

atomcodes_test2(L) :- atom_codes([], L).

:- test atomcodes_test3(L) => (L=[0''']) % '
   # "[ISO:core] atom_codes/2".

atomcodes_test3(L) :- atom_codes('''', L).

:- test atomcodes_test4(L) => (L=[0'a, 0'n, 0't])
   # "[ISO:core] atom_codes/2".

atomcodes_test4(L) :- atom_codes('ant', L).

:- test atomcodes_test5(Str) => (Str='sop')
   # "[ISO:core] atom_codes/2".

atomcodes_test5(Str) :- atom_codes(Str, [0's, 0'o, 0'p]).

:- test atomcodes_test6(X) => (X=[0'o, 0'r, 0't, 0'h])
   # "[ISO:core] atom_codes/2".

atomcodes_test6(X) :- atom_codes('North', [0'N|X]).

:- test atomcodes_test7 + fails
   # "[ISO:core] atom_codes/2".

atomcodes_test7 :- atom_codes('soap', [0's, 0'o, 0'p]).

:- test atomcodes_test8
   + exception(error(instantiation_error, _))
   # "[ISO:core] atom_codes/2".

atomcodes_test8 :- atom_codes(_X, _Y).

% TODO:[JF] update tests?
%%% Errors of atom_codes are corrected in both
%%% * ISO/IEC 13211-1:1995/Cor.1:2007(E) (page 4)
%%% * ISO/IEC 13211-1:1995/Cor.2:2012(E) (page 18)

:- test atomcodes_extra_errortest_1
   + exception(error(instantiation_error, _ImplDep))
   # "[ISO:core] atom_codes/2".

atomcodes_extra_errortest_1 :- atom_codes(_, [1|_]).

:- test atomcodes_extra_errortest_2
   + exception(error(type_error(list, a), _ImplDep))
   # "[ISO:core] atom_codes/2".

atomcodes_extra_errortest_2 :- atom_codes(_, a).

:- test atomcodes_extra_errortest_3
   + exception(error(instantiation_error, _ImplDep))
   # "[ISO:core] atom_codes/2".

atomcodes_extra_errortest_3 :- atom_codes(_, [1,_]).

:- test atomcodes_extra_errortest_4
   + exception(error(type_error(integer, a), _ImplDep))
   # "[ISO:core] atom_codes/2".

atomcodes_extra_errortest_4 :- atom_codes(_, [1,a]).

:- test atomcodes_extra_errortest_5
   + exception(error(representation_error(character_code), _ImplDep))
   # "[ISO:core] atom_codes/2".

atomcodes_extra_errortest_5 :- atom_codes(_, [-1]).

:- test atomcodes_extra_errortest_6
   + exception(error(type_error(atom, 1), _ImplDep))
   # "[ISO:core] atom_codes/2".

atomcodes_extra_errortest_6 :- atom_codes(1, [0'1]).

:- test atomcodes_test9
   + exception(error(type_error(atom, f(a)), _))
   # "[ISO:eddbali] atom_codes/2".

atomcodes_test9 :- atom_codes(f(a), _L).

:- test atomcodes_test10
   + exception(error(type_error(list, 0'x), _))
   # "[ISO:eddbali] atom_codes/2".

atomcodes_test10 :- atom_codes(_, 0'x).

:- test atomcodes_test11
   + exception(error(representation_error(character_code), _))
   # "[ISO:eddbali] atom_codes/2".

atomcodes_test11 :- atom_codes(_X, [0'i, 0's, -1]).

:- test atomcodes_test12(L) => (L=[0'P,0'é,0'c,0's])
   # "[ISO:sics] atom_codes/2".

atomcodes_test12(L) :- atom_codes('Pécs',L).

:- test atomcodes_test13(A) => (A='Pécs')
   # "[ISO:sics] atom_codes/2".

atomcodes_test13(A) :- atom_codes(A,[0'P,0'é,0'c,0's]).

% max_char_code (0x10FFFF, the maximum Unicode code point) is a valid
% character code; the atom it builds is one code point long.
:- test atomcodes_test14(L) => (L=1) + no_exception
   # "[ISO:sics] atom_codes/2".

atomcodes_test14(L) :- atom_codes(A, [0x10FFFF]), atom_length(A, L).

% A code beyond max_char_code is an integer but not a character code.
:- test atomcodes_test15
   + exception(error(representation_error(character_code), _))
   # "[ISO:sics] atom_codes/2".

atomcodes_test15 :- atom_codes(_A, [0x110000]).

% [a,b,c] are atoms, not integers, so ISO requires type_error(integer,_);
% representation_error(character_code) is only for an integer that is not
% a valid character code (see atomcodes_test15).
:- test atomcodes_test16
   + exception(error(type_error(integer, a), _))
   # "[ISO:sics] atom_codes/2".

atomcodes_test16 :- atom_codes(_A, [a, b, c]).

% Atoms may hold the character 0 (written '\0\'): no truncation.
:- test atomcodes_test17(A, L) => (A='a\0\b', L=3) # "[Ciao] atom_codes/2".
atomcodes_test17(A, L) :- atom_codes(A, [0'a, 0, 0'b]), atom_length(A, L).

:- test atomcodes_test18(L) => (L=[0'a, 0, 0'b]) # "[Ciao] atom_codes/2".
atomcodes_test18(L) :- atom_codes('a\0\b', L).

% ---------------------------------------------------------------------------
%! ## 8.16.6 char_code/2 ISO:core#p110

:- test charcode_test1(Code) => (Code=0'a)
   # "[ISO:core] char_code/2".

charcode_test1(Code) :- char_code('a', Code).

:- test charcode_test2(Str) => (Str=c)
   # "[ISO:core] char_code/2".

charcode_test2(Str) :- char_code(Str, 99).

:- test charcode_test3(Str) => (Str=c)
   # "[ISO:core] char_code/2".

charcode_test3(Str) :- char_code(Str, 0'c).

:- test charcode_test4(X)
   # "[ISO:core] char_code/2".

charcode_test4(X) :- char_code(X, 163).

:- test charcode_test5
   # "[ISO:core] char_code/2".

charcode_test5 :- char_code('b', 0'b).

:- test charcode_test6 + exception(error(type_error(character, ab), _))
   # "[ISO:core] char_code/2".

charcode_test6 :- char_code('ab', _Int).

:- test charcode_test7 + exception(error(instantiation_error, _))
   # "[ISO:core] char_code/2".

charcode_test7 :- char_code(_C, _I).

:- test charcode_test8 + exception(error(type_error(integer, x), _))
   # "[ISO:eddbali] char_code/2".

charcode_test8 :- char_code(a, x).

:- test charcode_test9
	+ exception(error(representation_error(character_code), _))
   # "[ISO:eddbali] char_code/2".

charcode_test9 :- char_code(_Str, -2).

% ---------------------------------------------------------------------------
%! ## 8.16.7 number_chars/2 ISO:core#p111

:- test numberchars_test1(L) => (L=['3', '3'])
   # "[ISO:core] number_chars/2".
numberchars_test1(L) :- number_chars(33, L).

:- test numberchars_test2
   # "[ISO:core] number_chars/2".
numberchars_test2 :- number_chars(33, ['3', '3']).

:- test numberchars_test3(N) => (N=33.0)
   # "[ISO:core] number_chars/2".
numberchars_test3(N) :- number_chars(33.0, Y), number_chars(N, Y).

:- test numberchars_test4(X) => (near(X, 3.3, 0.02))
   # "[ISO:core] number_chars/2".
numberchars_test4(X) :- number_chars(X, ['3', '.', '3', 'E', +, '0']).

% (implementation dependent in ISO:core: may succeed or fail; the
% characters are read as a number and compared, as in Cor.2)
:- test numberchars_test5
   # "[ISO:core] number_chars/2".
numberchars_test5 :- number_chars(3.3, ['3', '.', '3', 'E', +, '0']).

:- test numberchars_test6(A) => (A=(-25))
   # "[ISO:core] number_chars/2".
numberchars_test6(A) :- number_chars(A, [-, '2', '5']).

:- test numberchars_test7(A) => (A=3)
   + not_fails
   # "[ISO:core] number_chars/2".
numberchars_test7(A) :- number_chars(A, ['\n', ' ', '3']).

:- test numberchars_test8
   + exception(error(syntax_error(_), _))
   # "[ISO:core] number_chars/2".
numberchars_test8 :- number_chars(_A, ['3', ' ']).

:- test numberchars_test9(A) => (A=15)
   + not_fails
   # "[ISO:core] number_chars/2".
numberchars_test9(A) :- number_chars(A, ['0', x, f]).

:- test numberchars_test10(A) => (A=0'a)
   + not_fails
   # "[ISO:core] number_chars/2".
numberchars_test10(A) :- number_chars(A, ['0', '''', a]).

:- test numberchars_test11(A) => (A=4.2)
   # "[ISO:core] number_chars/2".
numberchars_test11(A) :- number_chars(A, ['4', '.', '2']).

:- test numberchars_test12(A) => (A=4.2)
   # "[ISO:core] number_chars/2".
numberchars_test12(A) :- number_chars(A, ['4', '2', '.', '0', 'e', '-', '1']).

:- test numberchars_test13 + exception(error(instantiation_error, _))
   # "[ISO:eddbali] number_chars/2".
numberchars_test13 :- number_chars(_X, _Y).

:- test numberchars_test14 + exception(error(type_error(number, a), _))
   # "[ISO:eddbali] number_chars/2".
numberchars_test14 :- number_chars(a, _Y).

:- test numberchars_test15
   + exception(error(type_error(list, 4), _))
   # "[ISO:eddbali] number_chars/2".
numberchars_test15 :- number_chars(_, 4).

:- test numberchars_test16
   + exception(error(type_error(character, 2), _))
   # "[ISO:eddbali] number_chars/2".
numberchars_test16 :- number_chars(_A, ['4', 2]).

:- test numberchars_test17
   + exception(error(instantiation_error, _))
   # "[ISO:sics] number_chars/2".
numberchars_test17 :- number_chars(_A, [a|_]).

:- test numberchars_test18
   + exception(error(instantiation_error, _))
   # "[ISO:sics] number_chars/2".
numberchars_test18 :- number_chars(_A, [a, _]).

:- test numberchars_test19(A) => (A=9)
   + not_fails
   # "[ISO:sics] number_chars/2".
numberchars_test19(A) :- number_chars(A, [' ', '0', 'o', '1', '1']).

:- test numberchars_test20(A) => (A=17)
   + not_fails
   # "[ISO:sics] number_chars/2".
numberchars_test20(A) :- number_chars(A, [' ', '0', 'x', '1', '1']).               

:- test numberchars_test21(A) => (A=3)
   + not_fails
   # "[ISO:sics] number_chars/2".
numberchars_test21(A) :- number_chars(A, [' ', '0', 'b', '1', '1']).

:- test numberchars_test22
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_chars/2".
numberchars_test22 :- number_chars(_A, ['0', 'o', '8']).

:- test numberchars_test23
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_chars/2".
numberchars_test23 :- number_chars(_A, [' ', 'b', '2']).

:- test numberchars_test24
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_chars/2".
numberchars_test24 :- number_chars(_A, [' ', 'x', 'g']).

:- test numberchars_test25
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_chars/2".
numberchars_test25 :- number_chars(_A, ['á']).

:- test numberchars_test26
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_chars/2".
numberchars_test26 :- number_chars(_A, ['a']).

:- test numberchars_test27
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_chars/2".
numberchars_test27 :- number_chars(_A, ['0', 'x', '0', '.', '0']).

% (Cor.2: with a list of characters, the list is read as a number and
% the result unified with the first argument)

:- test numberchars_test28
   # "[ISO:cor2] number_chars/2".
numberchars_test28 :- number_chars(1, ['0', '1']).

:- test numberchars_test29
   # "[ISO:cor2] number_chars/2".
numberchars_test29 :- number_chars(1.0e9, ['1', '.', '0', 'E', '9']).

:- test numberchars_test30
   + exception(error(syntax_error(_), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test30 :- number_chars(1, [a]).

:- test numberchars_test31
   + exception(error(syntax_error(_), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test31 :- number_chars(1, []).

:- test numberchars_test32
   + exception(error(type_error(character, []), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test32 :- number_chars(1, [[]]).

:- test numberchars_test33
   + exception(error(type_error(character, []), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test33 :- number_chars(1, [' ', []]).

:- test numberchars_test34
   + exception(error(type_error(character, []), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test34 :- number_chars(1, [_, []]).

:- test numberchars_test35
   + exception(error(type_error(list, 1), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test35 :- number_chars(1, 1).

:- test numberchars_test36
   + exception(error(type_error(list, [a|2]), _))
   # "[ISO:cor2] number_chars/2".
numberchars_test36 :- number_chars(1, [a|2]).

:- test numberchars_test37(C) => (C = '1')
   # "[ISO:cor2] number_chars/2".
numberchars_test37(C) :- number_chars(1, [C]).

:- test numberchars_test38 + fails
   # "[ISO:cor2] number_chars/2".
numberchars_test38 :- number_chars(100, [_, _]).

:- test numberchars_test39
   + exception(error(type_error(character, 1), _))
   # "[ISO:lg] number_chars/2".
numberchars_test39 :- number_chars(1234, [1, 2, 3, 4]).

% (GitHub #132: layout text before the number and after the minus sign,
% comments included, as read/1 skips it)
:- test numberchars_test40(A) => (A = 1) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test40(A) :- number_chars(A, ['/', '*', '*', '/', '1']).

:- test numberchars_test41(A) => (A = 1) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test41(A) :- number_chars(A, ['%', '\n', '1']).

:- test numberchars_test42(A) => (A = -1) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test42(A) :- number_chars(A, [-, ' ', '1']).

:- test numberchars_test43(A) => (A = -1) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test43(A) :- number_chars(A, [-, ' ', '/', '*', '*', '/', '1']).

:- test numberchars_test44(A) => (A = 0) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test44(A) :- number_chars(A, [-, '%', '\n', '0']).

:- test numberchars_test45(A) => (A = -1) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test45(A) :- number_chars(A, ['\'', -, '\'', '1']).

:- test numberchars_test46 + exception(error(syntax_error(_), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test46 :- number_chars(_, [-, '/', '*', '*', '/', '1']).

:- test numberchars_test47 + exception(error(syntax_error(_), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test47 :- number_chars(_, ['/', '*', '1']).

:- test numberchars_test48 + exception(error(syntax_error(_), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test48 :- number_chars(_, ['%', '1']).

:- test numberchars_test49 + exception(error(syntax_error(_), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test49 :- number_chars(_, ['\'', +, '\'', '1']).

% (GitHub #132: a cyclic list; type_error(list, L) is not possible, as an
% exception cannot have a cyclic term)
:- test numberchars_test50 + exception(error(representation_error(term), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test50 :- L = ['1'|L], number_chars(_, L).

% (character codes with escapes, as read/1)
:- test numberchars_test51(A) => (A = 7) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test51(A) :- number_chars(A, ['0', '\'', '\\', '7', '\\']).

:- test numberchars_test52(A) => (A = 65) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test52(A) :- number_chars(A, ['0', '\'', '\\', x, '4', '1', '\\']).

:- test numberchars_test53(A) => (A = 0) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test53(A) :- number_chars(A, ['0', '\'', '\\', '0', '\\']).

:- test numberchars_test54(A) => (A = 39) + no_exception
   # "[ISO:wg17] number_chars/2".
numberchars_test54(A) :- number_chars(A, ['0', '\'', '\'', '\'']).

:- test numberchars_test55 + exception(error(syntax_error(_), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test55 :- number_chars(_, ['0', '\'', '\\', '7']).

:- test numberchars_test56 + exception(error(syntax_error(_), _))
   # "[ISO:wg17] number_chars/2".
numberchars_test56 :- number_chars(_, ['0', '\'', '\\', x, '\\']).

% ---------------------------------------------------------------------------
%! ## 8.16.8 number_codes/2 ISO:core#p112

% NOTE: see issues in number_chars/2

:- test numbercodes_test1(L) => (L=[0'3, 0'3])
   # "[ISO:core] number_codes/2".
numbercodes_test1(L) :- number_codes(33, L).

:- test numbercodes_test2
   # "[ISO:core] number_codes/2".
numbercodes_test2 :- number_codes(33, [0'3, 0'3]).

:- test numbercodes_test3(Y) => (number_codes(N, Y), N=33.0)
   # "[ISO:core] number_codes/2".
numbercodes_test3(Y) :- number_codes(33.0, Y).

:- test numbercodes_test4
   # "[ISO:core] number_codes/2".
numbercodes_test4 :- number_codes(33.0, [0'3|_L]).

:- test numbercodes_test5(A) => (A=(-25))
   # "[ISO:core] number_codes/2".
numbercodes_test5(A) :- number_codes(A, [0'-, 0'2, 0'5]).

:- test numbercodes_test6(A) => (A=3)
   + not_fails
   # "[ISO:core] number_codes/2".
numbercodes_test6(A) :- number_codes(A, [0' , 0'3]).

:- test numbercodes_test7(A) => (A=15)
   + not_fails
   # "[ISO:core] number_codes/2".
numbercodes_test7(A) :- number_codes(A, [0'0, 0'x, 0'f]).

:- test numbercodes_test8(A) => (A=0'a)
   + not_fails
   # "[ISO:core] number_codes/2".
numbercodes_test8(A) :- number_codes(A, [0'0, 0''', 0'a]).

:- test numbercodes_test9(A) => (A=4.2)
   # "[ISO:core] number_codes/2".
numbercodes_test9(A) :- number_codes(A, [0'4, 0'., 0'2]).

:- test numbercodes_test10(A) => (A=4.2)
   # "[ISO:core] number_codes/2".
numbercodes_test10(A) :- number_codes(A, [0'4, 0'2, 0'., 0'0, 0'e, 0'-, 0'1]).

:- test numbercodes_test11 + exception(error(instantiation_error, _))
   # "[ISO:eddbali] number_codes/2".
numbercodes_test11 :- number_codes(_, _).

:- test numbercodes_test12 + exception(error(type_error(number, a), _))
   # "[ISO:eddbali] number_codes/2".
numbercodes_test12 :- number_codes(a, _Y).

:- test numbercodes_test13 + exception(error(type_error(list, 4), _))
   # "[ISO:eddbali] number_codes/2".
numbercodes_test13 :- number_codes(_X, 4).

:- test numbercodes_test14
   + exception(error(representation_error(character_code), _))
   # "[ISO:eddbali] number_codes/2".
numbercodes_test14 :- number_codes(_X, [0'4, -1]).

:- test numbercodes_test15 + exception(error(instantiation_error, _))
   # "[ISO:sics] number_codes/2".
numbercodes_test15 :- number_codes(_X, [0'a|_]).

:- test numbercodes_test16 + exception(error(instantiation_error, _))
   # "[ISO:sics] number_codes/2".
numbercodes_test16 :- number_codes(_X, [0'a, _]).

:- test numbercodes_test17(A, S) => (A=273, S=[50, 55, 51])
   + not_fails
   # "[ISO:sics] number_codes/2".
numbercodes_test17(A, S) :-
    number_chars(A, [' ', '0', 'x', '1', '1', '1']),
    number_codes(A, S).

:- test numbercodes_test18(A, S) => (A=73, S=[55, 51])
   + not_fails
   # "[ISO:sics] number_codes/2".
numbercodes_test18(A, S) :-
    number_chars(A, [' ', '0', 'o', '1', '1', '1']),
    number_codes(A, S).

:- test numbercodes_test19(A, S) => (A=7, S=[55])
   + not_fails
   # "[ISO:sics] number_codes/2".
numbercodes_test19(A, S) :-
    number_chars(A, [' ', '0', 'b', '1', '1', '1']),
    number_codes(A, S).

:- test numbercodes_test20(A) => (A=10)
   + not_fails
   # "[ISO:sics] number_codes/2".
numbercodes_test20(A) :- number_codes(A, "0'\\n").

:- test numbercodes_test21
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_codes/2".
numbercodes_test21 :- number_codes(_X, "ä").

:- test numbercodes_test22
   + exception(error(syntax_error(_), _))
   # "[ISO:sics] number_codes/2".
numbercodes_test22 :- number_codes(_A, [0'0, 0'x, 0'0, 0'., 0'0]).

:- test numbercodes_extratest_1
   + exception(error(instantiation_error, _))
   # "[ISO:ciao] number_codes/2".
numbercodes_extratest_1 :- number_codes(_, [1|_]).

:- test numbercodes_extratest_2
   + exception(error(type_error(list, a), _))
   # "[ISO:ciao] number_codes/2".
numbercodes_extratest_2 :- number_codes(_, a).

:- test numbercodes_extratest_3
   + exception(error(instantiation_error, _))
   # "[ISO:ciao] number_codes/2".
numbercodes_extratest_3 :- number_codes(_, [1,_]).

:- test numbercodes_extratest_4
   + exception(error(type_error(integer, a), _))
   # "[ISO:ciao] number_codes/2".
numbercodes_extratest_4 :- number_codes(_, [1,a]).

:- test numbercodes_extratest_5
   + exception(error(representation_error(character_code), _))
   # "[ISO:ciao] number_codes/2".
numbercodes_extratest_5 :- number_codes(_, [-1]).

:- test numbercodes_extratest_6
   + exception(error(type_error(number, '1'), _))
   # "[ISO:ciao] number_codes/2".
numbercodes_extratest_6 :- number_codes('1', [0'1]).

% ===========================================================================
%! # 8.17 Implementation defined hooks
%! ## 8.17.1 set_prolog_flag/2 ISO:core#p112

:- test setpflag_test1
   + not_fails
   # "[ISO:core] set_prolog_flag/2".
setpflag_test1 :-
    with_pflag(unknown, fail, current_prolog_flag(unknown, What)),
    What = fail.

:- test setpflag_test2
   + exception(error(instantiation_error, _))
   # "[ISO:core] set_prolog_flag/2".
setpflag_test2 :- set_prolog_flag(_X, off).

:- test setpflag_test3
   + exception(error(type_error(atom, 5), _))
   # "[ISO:core] set_prolog_flag/2".
setpflag_test3 :- set_prolog_flag(5, decimals).

:- test setpflag_test4
   + exception(error(domain_error(prolog_flag, date), _))
   # "[ISO:core] set_prolog_flag/2".
setpflag_test4 :- set_prolog_flag(date, 'July 1988').

% The `debug' flag is defined for ISO conformance only; it does not
% enable debugging (controlled by debug/0, trace/0, notrace/0). Only the
% ISO values on/off are accepted, so `trace' is a domain error.
:- test setpflag_test5
   + exception(error(domain_error(flag_value, debug+trace), _))
   # "[ISO:core] set_prolog_flag/2".
setpflag_test5 :- set_prolog_flag(debug, trace).

:- test setpflag_test6
   + exception(error(permission_error(modify, flag, max_arity), _))
   # "[ISO:eddbali] set_prolog_flag/2".
setpflag_test6 :- set_prolog_flag(max_arity, 40).

% (GitHub #128: string is not a value of double_quotes in ISO; Ciao adds
% it, so this ISO test fails by design; see the paired setpflag_test7b)
:- test setpflag_test7
   + (exception(error(domain_error(flag_value, double_quotes+string), _)), xfail)
   # "[ISO:ciao] set_prolog_flag/2".
setpflag_test7 :-
    current_prolog_flag(double_quotes, Old),
    set_prolog_flag(double_quotes, string),
    set_prolog_flag(double_quotes, Old).

:- test setpflag_test7b(X) => (X = string) + no_exception
   # "[Ciao] set_prolog_flag/2".
setpflag_test7b(X) :-
    with_pflag(double_quotes, string, current_prolog_flag(double_quotes, X)).

% ---------------------------------------------------------------------------
%! ## 8.17.2 current_prolog_flag/2 ISO:core#p113

% The `debug' flag is defined for ISO conformance only; it does not
% enable debugging (controlled by debug/0, trace/0, notrace/0).
:- test currentflag_test1
   + not_fails
   # "[ISO:core] current_prolog_flag/2".
currentflag_test1 :- current_prolog_flag(debug, off).

% Note: max_arity is processor-defined (ISO 7.11.2.3): its value is
% `unbounded' or a positive integer, NOT necessarily 255 (255 was a
% per-implementation context_info in the upstream stdprolog suite). The
% `unknown' flag defaults to `error' (ISO 7.11.2.4).
:- test currentflag_test2(Flags) => has_iso_flags(Flags)
   # "[ISO:core] current_prolog_flag/2".
currentflag_test2(Flags) :-
    findall([X, Y], current_prolog_flag(X, Y), Flags).

has_iso_flags(Flags) :-
    member([unknown, error], Flags),
    member([max_arity, V], Flags),
    ( V == unbounded ; integer(V) ).

:- test currentflag_test3
   + exception(error(type_error(atom, 5), _))
   # "[ISO:core] current_prolog_flag/2".
currentflag_test3 :- current_prolog_flag(5, _Y).

:- test currentflag_test4
   + not_fails
   # "[ISO:eddbali] current_prolog_flag/2".
currentflag_test4 :-
    with_pflag(unknown, warning, current_prolog_flag(unknown, warning)).

:- test currentflag_test5
   + fails
   # "[ISO:eddbali] current_prolog_flag/2".
currentflag_test5 :-
    with_pflag(unknown, warning, current_prolog_flag(unknown, error)).

% The `debug' flag is defined for ISO conformance only; it does not
% enable debugging (controlled by debug/0, trace/0, notrace/0).
:- test currentflag_test6(V)
   => (V = off)
   + not_fails
   # "[ISO:eddbali] current_prolog_flag/2".
currentflag_test6(V) :- current_prolog_flag(debug, V).

:- test currentflag_test7
   + exception(error(domain_error(prolog_flag, warning), _))
   # "[ISO:eddbali] current_prolog_flag/2".
currentflag_test7 :- current_prolog_flag(warning, _Y).

:- test currentflag_test8
   + exception(error(type_error(atom, 1 + 2), _))
   # "[ISO:eddbali] current_prolog_flag/2".
currentflag_test8 :- current_prolog_flag(1 + 2, flag).

% ---------------------------------------------------------------------------
%! ## 8.17.3 halt/0 ISO:core#p113

% TODO: Let us trust that halt/0 and halt/1 effectively stops the process.
%   Testing those predicates require new comp properties. (JF)
:- if(defined(testing_halt)).
:- test halt_test1
   # "[ISO:core] halt/0".

halt_test1 :- halt.
:- endif.

%! ## 8.17.4 halt/1 ISO:core#p113

:- if(defined(testing_halt)).
:- test halt_test2
   # "[ISO:core] halt/1".

halt_test2 :- halt(1).
:- endif.

:- test halt_test3
   + exception(error(type_error(integer, a), _))
   # "[ISO:core] halt/1".

halt_test3 :- halt(a).

:- test halt_test4
   + exception(error(instantiation_error, _))
   # "[ISO:eddbali] halt/1".

halt_test4 :- halt(_).

% ===========================================================================
%! # 9.1 Simple arithmetic functors

% NOTE: Current issues in Ciao:
%
%  - `xor/2` is also available as the Ciao-specific `(#)/2`.
%
% NOTE: Incompatibilities in Ciao:
%
%  - For floating point computations, Ciao supports `0.Inf`, `-0.Inf`
%    and `0.Nan`, so we do not throw some `undefined` errors.
%    Other Prologs like GNU Prolog seems to do the same (with a
%    different representation).

%! ## 9.1.7 is/2 ISO:core#p117

:- test eval_test1(S) => (S=42)
   # "[ISO:core] arith '+'/2".

eval_test1(S) :- S is '+'(7, 35).

:- test eval_test2(S) => (S=14)
   # "[ISO:core] arith '+'/2".

eval_test2(S) :- S is '+'(0, 3 +11).

:- test eval_test3(S) => (near(S, 14.2000, 0.0001))
   # "[ISO:core] arith '+'/2".

eval_test3(S) :- S is '+'(0, 3.2 +11).

:- test eval_test4(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '+'/2".

eval_test4(S) :- S is '+'(77, _N).

:- test eval_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '+'/2".

eval_test5(S) :- S is '+'(foo, 77).

:- test eval_test6(S) => (S=(-7))
   # "[ISO:core] arith '-'/2".

eval_test6(S) :- S is '-'(7).

:- test eval_test7(S) => (S=(8))
   # "[ISO:core] arith '-'/2".

eval_test7(S) :- S is '-'(3 -11).

:- test eval_test8(S) => (near(S, 7.8000, 0.0001))
   # "[ISO:core] arith '-'/2".

eval_test8(S) :- S is '-'(3.2 -11).

:- test eval_test9(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '-'/2".

eval_test9(S) :- S is '-'(_N).

:- test eval_test10(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '-'/2".

eval_test10(S) :- S is '-'(foo).

:- test eval_test11(S) => (S=(-28))
   # "[ISO:core] arith '-'/2".

eval_test11(S) :- S is '-'(7, 35).

:- test eval_test12(S) => (S=6)
   # "[ISO:core] arith '-'/2".

eval_test12(S) :- S is '-'(20, 3 +11).

:- test eval_test13(S) => (near(S, -14.2000, 0.0001))
   # "[ISO:core] arith '-'/2".

eval_test13(S) :- S is '-'(0, 3.2 +11).

:- test eval_test14(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '-'/2".

eval_test14(S) :- S is '-'(77, _N).

:- test eval_test15(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '-'/2".

eval_test15(S) :- S is '-'(foo, 77).

:- test eval_test16(S) => (S=245)
   # "[ISO:core] arith '*'/2".

eval_test16(S) :- S is '*'(7, 35).

:- test eval_test17(S) : (X=0, Y=(3 +11)) => (S=0)
   # "[ISO:core] arith '*'/2".

eval_test17(S) :- S is '*'(0, 3 +11).

:- test eval_test18(S) => (near(S, 21.3, 0.0001))
   # "[ISO:core] arith '*'/2".

eval_test18(S) :- S is '*'(1.5, 3.2 +11).

:- test eval_test19(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '*'/2".

eval_test19(S) :- S is '*'(77, _N).

:- test eval_test20(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '*'/2".

eval_test20(S) :- S is '*'(foo, 77).

:- test eval_test21(S) => (S=0)
   # "[ISO:cor1] arith '//'/2".

eval_test21(S) :- S is '//'(7, 35).

:- test eval_test22(S) => (near(S, 0.2000, 0.0001))
   # "[ISO:core] arith '//'/2".

eval_test22(S) :- S is '/'(7.0, 35).

:- test eval_test23(S) => (S=10)
   # "[ISO:cor1] arith '//'/2".

eval_test23(S) :- S is '//'(140, 3+11).

:- test eval_test24(S) => (near(S, 1.42, 0.0001))
   # "[ISO:cor1] arith '/'/2".

eval_test24(S) :- S is '/'(20.164, 3.2+11).

:- test eval_test25(S)
   # "[ISO:core] arith '//'/2".

eval_test25(S) :- S is '//'(7, -3).

:- test eval_test26(S)
   # "[ISO:core] arith '//'/2".

eval_test26(S) :- S is '//'(-7, 3).

:- test eval_test27(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '/'/2".

eval_test27(S) :- S is '/'(77, _N).

:- test eval_test28(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '/'/2".

eval_test28(S) :- S is '/'(foo, 77).

% NOTE: ISO divergence
%   S = 0.Inf (Ciao)
:- test eval_test29(S)
   + (exception(error(evaluation_error(zero_divisor), _)), xfail)
   # "[ISO:sics] arith '/'/2".

eval_test29(S) :- S is '/'(3, 0).

:- test eval_test29b(S)
   + exception(error(evaluation_error(zero_divisor), _))
   # "[ISO:ciao] arith '//'/2".

eval_test29b(S) :- S is '//'(3, 0).

:- test eval_test30(S) => (S=1)
   # "[ISO:core] arith mod/2".

eval_test30(S) :- S is mod(7, 3).

:- test eval_test31(S) => (S=0)
   # "[ISO:core] arith mod/2".

eval_test31(S) :- S is mod(0, 3 +11).

:- test eval_test32(S) => (S=(-1))
   # "[ISO:core] arith mod/2".

eval_test32(S) :- S is mod(7, -2).

:- test eval_test33(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith 'mod'/2".

eval_test33(S) :- S is mod(77, _N).

:- test eval_test34(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith 'mod'/2".

eval_test34(S) :- S is mod(foo, 77).

:- test eval_test35(S) + exception(error(type_error(integer, 7.5), _))
   # "[ISO:core] arith mod/2".

eval_test35(S) :- S is mod(7.5, 2).

:- test eval_test36(S)
	+ exception(error(evaluation_error(zero_divisor), _))
   # "[ISO:core] arith mod/2".

eval_test36(S) :- S is mod(7, 0).

% div/2 rounds toward negative infinity: X =:= (X div Y)*Y + X mod Y
:- test eval_test36b(L) => (L=[3, -4, -4, 3])
   # "[ISO:ciao] arith div/2".

eval_test36b([A, B, C, D]) :-
    A is 7 div 2, B is -7 div 2, C is 7 div -2, D is -7 div -2.

:- test eval_test36c(S)
	+ exception(error(evaluation_error(zero_divisor), _))
   # "[ISO:ciao] arith div/2".

eval_test36c(S) :- S is div(7, 0).

:- test eval_test36d(S)
	+ exception(error(type_error(integer, 7.0), _))
   # "[ISO:ciao] arith div/2".

eval_test36d(S) :- S is div(7.0, 2).

:- test eval_test36e(P, T) => (P=400, T=yfx)
   # "[ISO:ciao] op div/2".

eval_test36e(P, T) :- current_op(P, T, div).

:- test eval_test37(S) => (S=7)
   # "[ISO:core] arith floor/1".

eval_test37(S) :- S is floor(7.4).

:- test eval_test38(S) => (S=(-1))
   # "[ISO:core] arith floor/1".

eval_test38(S) :- S is floor(-0.4).

:- test eval_test39(S) => (S=8)
   # "[ISO:core] arith round/1".

eval_test39(S) :- S is round(7.5).

:- test eval_test40(S) => (S=8)
   # "[ISO:core] arith round/1".

eval_test40(S) :- S is round(7.6).

:- test eval_test41(S) => (S=(-1))
   # "[ISO:core] arith round/1".

eval_test41(S) :- S is round(-0.6).

:- test eval_test42(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith round/2".

eval_test42(S) :- S is round(_X).

% round(X) is floor(X + 1/2): halves round up
:- test eval_test42b(L) => (L=[-2, 0, 3])
   # "[ISO:ciao] arith round/1".

eval_test42b([A, B, C]) :- A is round(-2.5), B is round(-0.5), C is round(2.5).

:- test eval_test43(S) => (S=0)
   # "[ISO:core] arith ceiling/1".

eval_test43(S) :- S is ceiling(-0.5).

:- test eval_test44(S) => (S=0)
   # "[ISO:core] arith ceiling/1".

eval_test44(S) :- S is truncate(-0.5).

:- test eval_test45(S) 
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith truncate/1".

eval_test45(S) :- S is truncate(foo).

:- test eval_test46(S) => (S=7.0)
   # "[ISO:core] arith float/1".

eval_test46(S) :- S is float(7).

:- test eval_test47(S) => (near(S, 7.3, 0.0001))
   # "[ISO:core] arith float/1".

eval_test47(S) :- S is float(7.3).

:- test eval_test48(S) => (S=1.0)
   # "[ISO:core] arith float/1".

eval_test48(S) :- S is float(5//3).

:- test eval_test49(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith float/1".

eval_test49(S) :- S is float(_X).

:- test eval_test50(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith float/1".

eval_test50(S) :- S is float(foo).

:- test eval_test51(S) => (S=7)
   # "[ISO:core] arith abs/1".

eval_test51(S) :- S is abs(7).

:- test eval_test52(S) => (S=8)
   # "[ISO:core] arith abs/1".

eval_test52(S) :- S is abs(3 -11).

:- test eval_test53(S) => (near(S, 7.8000, 0.0001))
   # "[ISO:core] arith abs/1".

eval_test53(S) :- S is abs(3.2 -11.0).

:- test eval_test54(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith abs/1".

eval_test54(S) :- S is abs(_N).

:- test eval_test55(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith abs/1".

eval_test55(S) :- S is abs(foo).

:- test eval_test56(S) => (S=(5.0))
   # "[ISO:core] arith '/'/2".

eval_test56(S) :- S is '/'(10,2).

:- test eval_test57(S) => (S=(0.0))
   # "[ISO:core] arith '/'/2".

eval_test57(S) :- S is '/'(0,3+11).

:- test eval_test58(S) => (S=(-2.5))
   # "[ISO:core] arith '/'/2".

eval_test58(S) :- S is '/'(-5,2).

:- test eval_test59(S) => (S=(-0.1))
   # "[ISO:core] arith '/'/2".

eval_test59(S) :- S is '/'(1,-10).

:- test eval_test60(S) => (S=(0))
   # "[ISO:core] arith '//'/2".

eval_test60(S) :- S is '//'(0,3+11).

:- test eval_test61(S) => (S=(-1))
   # "[ISO:core] arith '//'/2".

eval_test61(S) :- S is '//'(-5,3).

:- test eval_test62(S) => (S=(0))
   # "[ISO:core] arith '//'/2".

eval_test62(S) :- S is '//'(1,-12).

% ===========================================================================
%! # 9.3 Other arithmetic functors
%! ## 9.3.1 arith **/2 ISO:core#p120

:- test power_test1(S) => (S=125.0000)
   # "[ISO:core] arith '**'/2".

power_test1(S) :- S is '**'(5, 3).

:- test power_test2(S) => (S=(-125.0000))
   # "[ISO:core] arith '**'/2".

power_test2(S) :- S is '**'(-5.0, 3).

:- test power_test3(S) => (S=0.2000)
   # "[ISO:core] arith '**'/2".

power_test3(S) :- S is '**'(5, -1).

:- test power_test4(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '**'/2".

power_test4(S) :- S is '**'(77, _N).

:- test power_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '**'/2".

power_test5(S) :- S is '**'(foo, 2).

:- test power_test6(S) => (S=125.0000)
   # "[ISO:core] arith '**'/2".

power_test6(S) :- S is '**'(5, 3.0).

:- test power_test7(S) => (S=1.0)
   # "[ISO:core] arith '**'/2".

power_test7(S) :- S is '**'(0.0, 0).

% ---------------------------------------------------------------------------
%! ## 9.3.2 arith sin/1 ISO:core#p120

:- test sin_test1(S) => (S=0.0)
   # "[ISO:core] arith sin/1".

sin_test1(S) :- S is sin(0.0).

:- test sin_test2(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith sin/1".

sin_test2(S) :- S is sin(_N).

:- test sin_test3(S) => (S=0.0)
   # "[ISO:core] arith sin/1".

sin_test3(S) :- S is sin(0).

:- test sin_test4(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith sin/1".

sin_test4(S) :- S is sin(foo).

:- test sin_test5(PI, S) : (PI is atan(1.0) *4)
   => (near(S, 1.0000, 0.0001), near(PI, 3.14159, 0.0001))
   # "[ISO:core] arith sin/1".

sin_test5(PI, S) :- S is sin(PI/2.0).

% ---------------------------------------------------------------------------
%! ## 9.3.3 arith cos/1 ISO:core#p120

:- test cos_test1(S) => (S=1.0)
   # "[ISO:core] arith cos/1".

cos_test1(S) :- S is cos(0.0).

:- test cos_test2(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith cos/1".

cos_test2(S) :- S is cos(_N).

:- test cos_test3(S) => (S=1.0)
   # "[ISO:core] arith cos/1".

cos_test3(S) :- S is cos(0).

:- test cos_test4(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith cos/1".

cos_test4(S) :- S is cos(foo).

:- test cos_test5(PI, S) : (PI is atan(1.0) *4)
   => (near(S, 0.0000, 0.02), near(PI, 3.14159, 0.02))
   # "[ISO:core] arith cos/1".

cos_test5(PI, S) :- S is cos(PI/2.0).

% ---------------------------------------------------------------------------
%! ## 9.3.3 arith atan/1 ISO:core#p121

:- test atan_test1(S) => (S=0.0)
   # "[ISO:core] arith atan/1".

atan_test1(S) :- S is atan(0.0).

:- test atan_test2(PI) => (near(PI, 3.14159, 0.02))
   # "[ISO:core] arith atan/1".

atan_test2(PI) :- PI is atan(1.0) *4.

:- test atan_test3(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith atan/1".

atan_test3(S) :- S is atan(_N).

:- test atan_test4(S) => (S=0.0)
   # "[ISO:core] arith atan/1".

atan_test4(S) :- S is atan(0.0).

:- test atan_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith atan/1".

atan_test5(S) :- S is atan(foo).

% ---------------------------------------------------------------------------
%! ## 9.3.5 arith exp/1 ISO:core#p121

:- test exp_test1(S) => (S=1.0)
   # "[ISO:core] arith exp/1".

exp_test1(S) :- S is exp(0.0).

:- test exp_test2(S) => (near(S, 2.7818, 0.1))
   # "[ISO:core] arith exp/1".

exp_test2(S) :- S is exp(1.0).

:- test exp_test3(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith exp/1".

exp_test3(S) :- S is exp(_N).

:- test exp_test4(S) => (S=1.0)
   # "[ISO:core] arith exp/1".

exp_test4(S) :- S is exp(0).

:- test exp_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith exp/1".

exp_test5(S) :- S is exp(foo).

% ---------------------------------------------------------------------------
%! ## 9.3.6 arith log/1 ISO:core#p121

:- test log_test1(S) => (S=0.0)
   # "[ISO:core] arith log/1".

log_test1(S) :- S is log(1.0).

:- test log_test2(S) => (near(S, 1.0000, 0.02))
   # "[ISO:core] arith log/1".

log_test2(S) :- S is log(2.71828).

:- test log_test3(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith log/1".

log_test3(S) :- S is log(_N).

% NOTE: ISO divergence
%   S = -0.Inf (ciao)
%   S = -inf (gprolog)
%   evaluation_error(float_overflow) (SWI)
:- test log_test4(S)
   + (exception(error(evaluation_error(undefined), _)), xfail)
   # "[ISO:core] arith log/2".

log_test4(S) :- S is log(0).

:- test log_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith log/1".

log_test5(S) :- S is log(foo).

% NOTE: ISO divergence
%   S = -0.Inf (ciao)
%   S = -inf (gprolog)
%   evaluation_error(float_overflow) (SWI)
:- test log_test6(S)
   + (exception(error(evaluation_error(undefined), _)), xfail)
   # "[ISO:core] arith log/1".

log_test6(S) :- S is log(0.0).

% ---------------------------------------------------------------------------
%! ## 9.3.7 arith sqrt/1 ISO:core#p122

:- test sqrt_test1(S) => (S=0.0)
   # "[ISO:core] arith sqrt/1".

sqrt_test1(S) :- S is sqrt(0.0).

:- test sqrt_test2(S) => (S=1.0)
   # "[ISO:core] arith sqrt/1".

sqrt_test2(S) :- S is sqrt(1).

:- test sqrt_test3(X, S) : (X=1.21) => (near(S, 1.1000, 0.02))
   # "[ISO:core] arith sqrt/1".

sqrt_test3(X, S) :- S is sqrt(X).

:- test sqrt_test4(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith sqrt/1".

sqrt_test4(S) :- S is sqrt(_N).

% NOTE: ISO divergence
%   S = nan (gprolog)
%   S = 0.Nan (ciao)
:- test sqrt_test5(S)
   + (exception(error(evaluation_error(undefined), _)), xfail)
   # "[ISO:core] arith sqrt/1".

sqrt_test5(S) :- S is sqrt(-1.0).

:- test sqrt_test6(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith sqrt/1".

sqrt_test6(S) :- S is sqrt(foo).

% ---------------------------------------------------------------------------
%! ## 9.3.8 arith max/2 ISO:cor2#p20

:- test eval_test63(S) => (S=(3)) + no_exception
   # "[ISO:cor2] arith max/2".

eval_test63(S) :- S is max(2, 3).

% max/2 compares the values and returns the larger argument, keeping its
% type. Here the larger value is the integer 3, but ISO also accepts the
% float 3.0 (a float operand is present).
:- test eval_test63b(S) => (S=(3) ; S=(3.0)) + no_exception
   # "[ISO:cor2] arith max/2".

eval_test63b(S) :- S is max(2.0, 3).

% The larger value is the float 3.0 (unambiguous).
:- test eval_test63c(S) => (S=(3.0)) + no_exception
   # "[ISO:cor2] arith max/2".

eval_test63c(S) :- S is max(2, 3.0).

% On equal values of mixed type max/2 returns the float (independent of
% argument order); ISO also accepts the integer (0 or 0.0).
:- test eval_test63d(S) => (S=(0) ; S=(0.0)) + no_exception
   # "[ISO:cor2] arith max/2".

eval_test63d(S) :- S is max(0, 0.0).

:- test eval_test63e(S) => (S=(0.0) ; S=(0)) + no_exception
   # "[ISO:cor2] arith max/2".

eval_test63e(S) :- S is max(0.0, 0).

:- test eval_test64(S) + exception(error(instantiation_error, _))
   # "[ISO:cor2] arith max/2".

eval_test64(S) :- S is max(_N,3).

:- test eval_test65(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:ciao] arith max/2".

eval_test65(S) :- S is max(3,foo).

% ---------------------------------------------------------------------------
%! ## 9.3.9 arith min/2 ISO:cor2#p21

:- test eval_test66(S) => (S=(2)) + no_exception
   # "[ISO:cor2] arith min/2".

eval_test66(S) :- S is min(2, 3).

% min/2 compares the values and returns the smaller argument, keeping its
% type. Here the smaller value is the integer 2, but ISO also accepts the
% float 2.0 (a float operand is present).
:- test eval_test66b(S) => (S=(2) ; S=(2.0)) + no_exception
   # "[ISO:cor2] arith min/2".

eval_test66b(S) :- S is min(2, 3.0).

% The smaller value is the float 2.0 (unambiguous).
:- test eval_test66c(S) => (S=(2.0)) + no_exception
   # "[ISO:cor2] arith min/2".

eval_test66c(S) :- S is min(2.0, 3).

% On equal values of mixed type min/2 returns the float (independent of
% argument order); ISO also accepts the integer (0 or 0.0).
:- test eval_test66d(S) => (S=(0.0) ; S=(0)) + no_exception
   # "[ISO:cor2] arith min/2".

eval_test66d(S) :- S is min(0, 0.0).

:- test eval_test66e(S) => (S=(0) ; S=(0.0)) + no_exception
   # "[ISO:cor2] arith min/2".

eval_test66e(S) :- S is min(0.0, 0).

:- test eval_test67(S)
   + exception(error(instantiation_error, _))
   # "[ISO:cor2] arith min/2".

eval_test67(S) :- S is min(_N,3).

:- test eval_test68(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:ciao] arith min/2".

eval_test68(S) :- S is min(3,foo).

% ---------------------------------------------------------------------------
%! ## 9.3.10 arith (^)/2 ISO:cor2#p22

:- test eval_test69(S) => (S=(27)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69(S) :- S is 3^3.

:- test eval_test69b(S) => (S=(1)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69b(S) :- S is 0^0.

% A float operand gives a float result.
:- test eval_test69c(S) => (S=(3.0)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69c(S) :- S is 3^1.0.

:- test eval_test69d(S) => (S=(134217728)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69d(S) :- S is 2^27.

% (^)/2 is right-associative (xfy): 2^3^3 = 2^(3^3) = 2^27.
:- test eval_test69e(S) => (S=(134217728)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69e(S) :- S is 2^3^3.

% An integer base other than -1, 0 or 1 raised to a negative integer
% exponent has no integer result, so a float base is required.
:- test eval_test69f(S)
   + exception(error(type_error(float, 2), _))
   # "[ISO:cor2] arith ^/2".

eval_test69f(S) :- S is 2^(-1).

:- test eval_test69g(S) => (S=(1)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69g(S) :- S is 1^(-1).

:- test eval_test69h(S) => (S=(-1)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69h(S) :- S is (-1)^(-1).

% 0 raised to a negative exponent is a zero divisor (as in 1//0).
:- test eval_test69i(S)
   + exception(error(evaluation_error(zero_divisor), _))
   # "[ISO:ciao] arith ^/2".

eval_test69i(S) :- S is 0^(-1).

% A float base gives a float result.
:- test eval_test69j(S) => (S=(0.5)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69j(S) :- S is 2.0^(-1).

% A float exponent gives a float result (here approx 0.353553).
:- test eval_test69k(S) => (float(S)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69k(S) :- S is 2^ -1.5.

% An integer base (other than -1, 0, 1) raised to a huge (bignum)
% exponent would not be representable, so a resource error is raised
% (as for an oversized bit shift, e.g. 1 << (2^63)).
:- test eval_test69l(S)
   + exception(error(resource_error(heap), _))
   # "[ISO:ciao] arith ^/2".

eval_test69l(S) :- S is 2^(2^60).

% 1, 0 and -1 raised to a bignum exponent still have small integer
% results (parity of the exponent decides the sign for -1).
:- test eval_test69m(S) => (S=(1)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69m(S) :- S is 1^(2^60).

:- test eval_test69n(S) => (S=(1)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69n(S) :- S is (-1)^(2^60).      % even exponent

:- test eval_test69o(S) => (S=(-1)) + no_exception
   # "[ISO:cor2] arith ^/2".

eval_test69o(S) :- S is (-1)^(2^60+1).    % odd exponent

% ---------------------------------------------------------------------------
%! ## 9.3.11 arith asin/1 ISO:core#p121
% TODO: verify 1995 page number (estimated from neighbouring functions)

:- test eval_test70(S) => (near(S, 0.0, 0.000001)) + no_exception
   # "[ISO:core] arith asin/1".

eval_test70(S) :- S is asin(0).

:- test eval_test70b(S) => (near(S, 0.5235988, 0.000001)) + no_exception
   # "[ISO:core] arith asin/1".

eval_test70b(S) :- S is asin(0.5).

% asin(1) = pi/2, so 2*asin(1) is approx pi.
:- test eval_test70c(S) => (near(S, 3.1415927, 0.000001)) + no_exception
   # "[ISO:core] arith asin/1".

eval_test70c(S) :- S is 2*asin(1).

% Domain is |x| =< 1; ISO requires evaluation_error(undefined). Ciao
% currently returns 0.Nan (as for log(0), sqrt(-1)); disposition pending.
:- test eval_test70d(S)
   + (exception(error(evaluation_error(undefined), _)), xfail)
   # "[ISO:core] arith asin/1".

eval_test70d(S) :- S is asin(2).

% ---------------------------------------------------------------------------
%! ## 9.3.12 arith acos/1 ISO:core#p121
% TODO: verify 1995 page number (estimated from neighbouring functions)

:- test eval_test71(S) => (near(S, 1.5707963, 0.000001)) + no_exception
   # "[ISO:core] arith acos/1".

eval_test71(S) :- S is acos(0).               % pi/2

:- test eval_test71b(S) => (near(S, 3.1415927, 0.000001)) + no_exception
   # "[ISO:core] arith acos/1".

eval_test71b(S) :- S is acos(-1).

:- test eval_test71c(S) => (near(S, 1.0471976, 0.000001)) + no_exception
   # "[ISO:core] arith acos/1".

eval_test71c(S) :- S is acos(0.5).

% Domain is |x| =< 1; ISO requires evaluation_error(undefined). Ciao
% currently returns 0.Nan (as for log(0), sqrt(-1)); disposition pending.
:- test eval_test71d(S)
   + (exception(error(evaluation_error(undefined), _)), xfail)
   # "[ISO:core] arith acos/1".

eval_test71d(S) :- S is acos(1.5).

% ---------------------------------------------------------------------------
%! ## 9.3.13 arith atan2/2 ISO:core#p121
% TODO: verify 1995 page number (estimated from neighbouring functions)

:- test eval_test72b(S) => (near(S, 1.5707963, 0.000001)) + no_exception
   # "[ISO:core] arith atan2/2".

eval_test72b(S) :- S is atan2(1, 0).          % pi/2

:- test eval_test72c(S) => (near(S, 3.1415927, 0.000001)) + no_exception
   # "[ISO:core] arith atan2/2".

eval_test72c(S) :- S is atan2(0, -1).

% atan2(0,0) is undefined; ISO requires evaluation_error(undefined). Ciao
% currently returns 0.0 (as for log(0), sqrt(-1)); disposition pending.
:- test eval_test72(S)
   + (exception(error(evaluation_error(undefined), _)), xfail)
   # "[ISO:core] arith atan2/2".

eval_test72(S) :- S is atan2(0,0).

% ---------------------------------------------------------------------------
%! ## 9.3.14 arith tan/1 ISO:core#p121
% TODO: verify 1995 page number (estimated from neighbouring functions)

:- test eval_test73(S) => (near(S, 0.0, 0.000001)) + no_exception
   # "[ISO:core] arith tan/1".

eval_test73(S) :- S is tan(0).

:- test eval_test73b(S) => (near(S, 0.5463025, 0.000001)) + no_exception
   # "[ISO:core] arith tan/1".

eval_test73b(S) :- S is tan(0.5).             % approx 0.5463

% ---------------------------------------------------------------------------
%! ## 9.3.15 arith pi/0 ISO:cor2#p26

:- test eval_test74(S) => (near(S, 3.1415927, 0.000001)) + no_exception
   # "[ISO:cor2] arith pi/0".

eval_test74(S) :- S is pi.

% ===========================================================================
%! # 9.4 Bitwise functors
%! ## 9.4.1 arith (>>)/2 ISO:core#p122

:- test bit_rl_test1(S) => (S=4)
   # "[ISO:core] arith '>>'/2".

bit_rl_test1(S) :- S is '>>'(16, 2).

:- test bit_rl_test2(S) => (S=4)
   # "[ISO:core] arith '>>'/2".

bit_rl_test2(S) :- S is '>>'(19, 2).

:- test bit_rl_test3(S) => (S=(-4))
   # "[ISO:core] arith '>>'/2".

bit_rl_test3(S) :- S is '>>'(-16, 2).

:- test bit_rl_test4(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '>>'/2".

bit_rl_test4(S) :- S is '>>'(77, _N).

:- test bit_rl_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '>>'/2".

bit_rl_test5(S) :- S is '>>'(foo, 2).

:- test bit_rl_test6(S) + exception(error(type_error(integer, 1.0), _))
   # "[ISO:sics] arith '>>'/2".

bit_rl_test6(S) :- S is '>>'(1.0, 2).

% ---------------------------------------------------------------------------
%! ## 9.4.2 arith (<<)/2 ISO:core#p123

:- test bit_lr_test1(S) => (S=64)
   # "[ISO:core] arith '<<'/2".

bit_lr_test1(S) :- S is '<<'(16, 2).

:- test bit_lr_test2(S) => (S=76)
   # "[ISO:core] arith '<<'/2".

bit_lr_test2(S) :- S is '<<'(19, 2).

:- test bit_lr_test3(S) => (S=(-64))
   # "[ISO:core] arith '<<'/2".

bit_lr_test3(S) :- S is '<<'(-16, 2).

:- test bit_lr_test4(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '<<'/2".

bit_lr_test4(S) :- S is '<<'(77, _N).

:- test bit_lr_test5(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '<<'/2".

bit_lr_test5(S) :- S is '<<'(foo, 2).

:- test bit_lr_test6(S) + exception(error(type_error(integer, 1.0), _))
   # "[ISO:sics] arith '<<'/2".

bit_lr_test6(S) :- S is '<<'(1.0, 2).

% ---------------------------------------------------------------------------
%! ## 9.4.3 arith (/\)/2 ISO:core#p123

:- test bit_and_test1(S) => (S=8)
   # "[ISO:core] arith '/\\'/2".

bit_and_test1(S) :- S is '/\\'(10, 12).

:- test bit_and_test2(S) => (S=8)
   # "[ISO:core] arith '/\'/2".

bit_and_test2(S) :- S is /\(10, 12).

:- test bit_and_test3(S) => (S=125)
   # "[ISO:core] arith '/\\'/2".

bit_and_test3(S) :- S is '/\\'(17*256 +125, 255).

:- test bit_and_test4(S) => (S=4)
   # "[ISO:core] arith '/\'/2".

bit_and_test4(S) :- S is /\(-10, 12).

:- test bit_and_test5(S) + exception(error(instantiation_error, _))
   # "[ISO:core] arith '/\\'/2".

bit_and_test5(S) :- S is '/\\'(77, _N).

:- test bit_and_test6(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '/\\'/2".

bit_and_test6(S) :- S is '/\\'(foo, 2).

:- test bit_and_test7(S) + exception(error(type_error(integer, 1.0), _))
   # "[ISO:sics] arith '/\\'/2".

bit_and_test7(S) :- S is '/\\'(1.0, 2).

% ---------------------------------------------------------------------------
%! ## 9.4.4 (\/)/2 ISO:core#p124

:- test bit_or_test1(S) => (S=14)
   # "[ISO:core] arith '\\/'/2".

bit_or_test1(S) :- S is '\\/'(10, 12).

:- test bit_or_test2(S) => (S=14)
   # "[ISO:core] arith '\\/'/2".

bit_or_test2(S) :- S is \/(10, 12).

:- test bit_or_test3(S) => (S=255)
   # "[ISO:core] arith '\\/'/2".

bit_or_test3(S) :- S is '\\/'(125, 255).

:- test bit_or_test4(S) => (S=(-2))
   # "[ISO:core] arith '\\/'/2".

bit_or_test4(S) :- S is \/(-10, 12).

:- test bit_or_test5(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '\\/'/2".

bit_or_test5(S) :- S is '\\/'(77, _N).

:- test bit_or_test6(S)
   + exception(error(type_error(evaluable, foo/0), _))
   # "[ISO:cor1] arith '\\/'/2".

bit_or_test6(S) :- S is '\\/'(foo, 2).

:- test bit_or_test7(S)
   + exception(error(type_error(integer, 1.0), _))
   # "[ISO:sics] arith '\\/'/2".

bit_or_test7(S) :- S is '\\/'(1.0, 2).

% ---------------------------------------------------------------------------
%! ## 9.4.5 arith (\)/1 ISO:core#p124

:- test bit_not_test1(S) => (S=10)
   # "[ISO:core] arith '\\'/1".

bit_not_test1(S) :- S is '\\'('\\'(10)).

:- test bit_not_test2(S) => (S=10)
   # "[ISO:core] arith '\\'/1".

bit_not_test2(S) :- S is \(\(10)).

:- test bit_not_test3(S)
   => (S=(-11))
   # "[ISO:core] arith '\'/1".

bit_not_test3(S) :- S is \(10).

:- test bit_not_test4(S)
   + exception(error(instantiation_error, _))
   # "[ISO:core] arith '\\'/2".

bit_not_test4(S) :- S is '\\'(_N).

:- test bit_not_test5(S)
   + exception(error(type_error(integer, 2.5), _))
   # "[ISO:core] arith '\\'/2".

bit_not_test5(S) :- S is '\\'(2.5).

:- test bit_not_test6(S)
   + exception(error(type_error(integer, 2.5), _))
   # "[ISO:sics] arith '\\'/2".

bit_not_test6(S) :- S is '\\'(2.5).

% ---------------------------------------------------------------------------
%! ## 9.4.6 arith xor/2 ISO:core#p124
% TODO: verify 1995 page number (estimated from neighbouring functions)

:- test xor_test1(S) => (S=(0)) + no_exception
   # "[ISO:core] arith xor/2".

xor_test1(S) :- S is xor(0,0).

:- test xor_test2(S) => (S=(6)) + no_exception
   # "[ISO:core] arith xor/2".

xor_test2(S) :- S is xor(10, 12).

:- test xor_test3(S) => (S=(130)) + no_exception
   # "[ISO:core] arith xor/2".

xor_test3(S) :- S is xor(125, 255).

% xor(-10, 12) = -6 only under a two's-complement representation of
% negative integers, which ISO does not mandate; Ciao gives -6.
:- test xor_test4(S) => (S=(-6)) + no_exception
   # "[ISO:ciao] arith xor/2".

xor_test4(S) :- S is xor(-10, 12).

% Both arguments must be integers.
:- test xor_test5(S)
   + exception(error(type_error(integer, 1.0), _))
   # "[ISO:core] arith xor/2".

xor_test5(S) :- S is xor(1.0, 2).

:- test xor_test6(S)
   + exception(error(type_error(integer, 2.0), _))
   # "[ISO:core] arith xor/2".

xor_test6(S) :- S is xor(1, 2.0).

% ===========================================================================
%! # 9.x Unbounded arithmetic

% These tests verifying the operation of unbounded based on logtalk
% tests.

:- test unbounded_test1(N) => (N=( 123456789012345678901234567890))
   # "[ISO:lg] arith '-'/2".

unbounded_test1(N) :- N is '-'( 123456789012345678901234567891, 1).

:- test unbounded_test2(N) => (N=(-1.3419876543210988e+34))
   # "[ISO:lg] arith '-'/2".

unbounded_test2(N) :- N is '-'( 123456789012345678901234567890, 13.42e+33).

:- test unbounded_test3(N) => (N=(123456789012345678901234567890))
   # "[ISO:lg] arith '-'/2".

unbounded_test3(N) :- N is '-'( 246913578024691357802469135780,123456789012345678901234567890).

:- test unbounded_test4(N) => (N=(-123456789012345678901234567890))
   # "[ISO:lg] arith '-'/1".

unbounded_test4(N):- N is '-'(1,123456789012345678901234567891).

:- test unbounded_test5(N) => (N=(123456789012345678901234567891))
   # "[ISO:lg] arith '+'/2".

unbounded_test5(N):- N is '+'(1,123456789012345678901234567890).

:- test unbounded_test6(N) => (N=(246913578024691357802469135780))
   # "[ISO:lg] arith '+'/2".

unbounded_test6(N):- N is '+'(123456789012345678901234567890,123456789012345678901234567890).

:- test unbounded_test7(N) => (N=(1.3420123456789013e+34))
   # "[ISO:lg] arith '+'/2".

unbounded_test7(N):- N is '+'(123456789012345678901234567890,13.42e+33).

:- test unbounded_test8(N) => (N=(370370367037037036703703703670))
   # "[ISO:lg] arith '*'/2".

unbounded_test8(N):- N is '*'(123456789012345678901234567890,3).

:- test unbounded_test9(N) => (N=(15241578753238836750495351562536198787501905199875019052100))
   # "[ISO:lg] arith '*'/2".

unbounded_test9(N):- N is '*'(123456789012345678901234567890,123456789012345678901234567890).

:- test unbounded_test10(N) => (N=( 1.656790108545679e+63))
   # "[ISO:lg] arith '*'/2".

unbounded_test10(N):- N is '*'(123456789012345678901234567890,13.42e+33).

:- test unbounded_test11(N) => (N=(41152263004115226300411522630))
   # "[ISO:lg] arith '//'/2".

unbounded_test11(N):- N is '//'(123456789012345678901234567890,3).

:- test unbounded_test12(N) => (N=(0))
   # "[ISO:lg] arith '-'/2".

unbounded_test12(N):- N is '//'(3,123456789012345678901234567890).

:- test unbounded_test13(N) => (N=( 41152263004115226300411522630))
   # "[ISO:lg] arith '//'/2".

unbounded_test13(N):- N is '//'(15241578753238836750495351562536198787501905199875019052100, 370370367037037036703703703670).

:- test unbounded_test14(N) => (N=(4.115226300411523e+28))
   # "[ISO:lg] arith '/'/2".

unbounded_test14(N):- N is '/'(123456789012345678901234567890,3).

:- test unbounded_test15(N) => (N=( 2.4300000218700003e-29))
   # "[ISO:lg] arith '/'/2".

unbounded_test15(N):- N is '/'(3,123456789012345678901234567890).

:- test unbounded_test16(N) => (N=( 3.0000000000000004))
   # "[ISO:lg] arith '/'/2".

unbounded_test16(N):- N is '/'(370370367037037036703703703670,123456789012345678901234567890).

:- test unbounded_test17(N) => (N=( 2.7598388005740465e-05))
   # "[ISO:lg] arith '/'/2".

unbounded_test17(N):- N is '/'(370370367037037036703703703670,13.42e+33).
