:- bundle(iso_tests).
% An ISO Prolog test suite for Ciao
version('1.26.1'). % (same as 'core')
depends([
  core
]).
alias_paths([
  iso_tests = src
]).
lib('src').
test_dir('src').
% manual('iso_tests', [main='doc/SETTINGS.pl']).
