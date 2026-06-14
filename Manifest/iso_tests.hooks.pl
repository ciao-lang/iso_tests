:- module(_, [], [ciaobld(bundlehooks)]).

:- use_module(ciaobld(ciaoc_aux), [invoke_ciaosh_batch/2]).
:- use_module(library(bundle/bundle_paths), [bundle_path/3]).
:- use_module(ciaobld(messages_aux),
    [normal_message/2, verbose_message/2]).

'$builder_hook'(test) :- !,
    % Run ISO-prolog tests
%    runtests_dir(iso_tests, 'src').
    % TODO: Implement xfail in unittests?
    FilterO = regexp("\\[\\(ISO|Ciao\\).*\\].*"),
    FilterX = regexp("\\[XFAIL-ISO.*\\].*"),
    invoke_ciaosh_batch([
      use_module(library(unittest)),
      use_module(ciaobld(messages_aux), [normal_message/2]),
      ( normal_message("running ISO conformance tests", []),
        run_tests(iso_tests(iso_tests), [filter(FilterO)], [check, show_results, status(St)]),
        normal_message("running ISO divergence tests (XFAIL-ISO)", []),
        run_tests(iso_tests(iso_tests), [filter(FilterX)], [check, show_results, status(_)]),
        halt(St)
      )
    ], [status(S)]),
    S = 0.
