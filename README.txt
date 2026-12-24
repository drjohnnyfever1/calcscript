calcscript
==========

A calculator and a small programming language, written in C89. The
arithmetic matches the current C89 calculator. The greeting does not.


BUILD
-----

    gcc -std=c89 -pedantic -Wall -O2 -o calcscript calcscript.c

MinGW:

    gcc -std=c89 -pedantic -O2 -o calcscript.exe calcscript.c

MSVC:

    cl /O2 /Fe:calcscript.exe calcscript.c


WHAT CHANGED
------------

Same operators, functions, exact mode, --approx, --decimal, degrees,
and precision as the C89 calculator. The interactive prompt is >.

easter takes a year and prints that year's Western Easter Sunday.

    ./calcscript easter 2026
    ./calcscript --prec 8 10/3
    ./calcscript --file program.calc
    ./calcscript --batch program.calc

easter 2026 prints:

    Easter Sunday, April 5, 2026

Years run from 1 to 9999 and use the Gregorian computus. Years before
1583 are the proleptic Gregorian date, not the historical Julian date.
A missing or bad year exits 1.

The calculator example still prints:

    10/3 = 3.33333333


LANGUAGE
--------

Functions, tests, and loops are expressions. Several statements on
one line are separated by a semicolon.

In normal interactive mode, Enter ends the line and runs it. Nothing
is kept for the next line, so a program cannot span lines there. An
empty Enter prints another >. An unfinished line, such as 1+ or an
unclosed (, is an error, not a request for more input. The examples
below are separate entries, and each one runs when you press Enter.

To type a program across lines, type batch. Enter then stores the
line instead of running it, and the prompt is batch>. run executes
the program. cancel discards it. A saved file is the other way:
--file prints every step, and --batch prints only bare expressions.

    $a = 2 ^ 100
    $a * 3
    fn square($x) = $x * $x
    fn nfact($n) = if $n <= 1 then 1 else $n * nfact($n - 1)
    hypot(3, 4)
    hypot(2, 3, 6, 6, 6)
    let $s = 3 in $s * $s
    sum($i, 1, 100, $i)
    prod($i, 1, 5, $i)
    $n = 5; $s = 0; while $n > 0 do ($s = $s + $n; $n = $n - 1); $s
    nfact(6)

$name is a variable of at most 31 characters. A bare word is a command
(easter, funcs, exact) or a function (sin, square). $ans is the previous
result. ans still works as that same built-in. You cannot assign to
$ans. A name like $sin is a variable and does not replace sin.

if cond then a else b evaluates only the chosen branch. Comparisons
are < <= > >= == !=. not, and, and or are logical: a nonzero value is
true, and the result is 1 or 0. and is tighter than or, and both are
looser than comparisons, so 2 < 3 and 4 > 1 is 1. and skips its right
side when the left is zero. or skips its right side when the left is
nonzero. 0 and 1/0 is 0. 1 or 1/0 is 1. sum and prod
take a $ index and integer bounds. while cond do body repeats the
body while the condition is not zero and returns the last body value,
or 0 if it never runs. Put several assignments in parentheses:
($s = $s + $n; $n = $n - 1). There is no recursion limit. A loop or a
recursive call runs until it finishes or the process runs out of
memory. funcs lists what you defined.

A semicolon inside parentheses stays in that expression. A semicolon
outside parentheses splits statements, so a function body that needs
several steps must wrap them in parentheses. Builtin function names
cannot be redefined. Quote comparisons in the shell so < is not a
redirect.


MODES
-----

    Switch        Environment      Interactive   Effect
    ------        -----------      -----------   ------
    --exact       (default)        exact         exact rationals
    --approx      CALC_APPROX=1    approx        decimal arithmetic
    --decimal     CALC_DECIMAL=1   decimal       print exact results
                                               as decimals
    --fraction    (default)        fraction      print n/d = decimal
    --deg         CALC_DEG=1       deg           trig in degrees
    --rad         (default)        rad           radians
    --prec N                       (none)        fractional digits
                                                 default 100, minimum 5
    --file PATH                    (none)        load a saved program
    -f PATH                        (none)        same as --file PATH
    --batch PATH                   (none)        run a program quietly
    -b PATH                        (none)        same as --batch PATH

An environment value that is empty or starts with 0 is off. Flags
override the environment.

decimal only changes printing. After --decimal 10/3, ans*3 is still
10. --approx switches the arithmetic itself to decimals.


SAVED PROGRAMS
--------------

    ./calcscript --file program.calc
    ./calcscript -f program.calc --prec 20
    ./calcscript --batch program.calc
    ./calcscript --batch primes.calc

primes.calc is included. It prints 1060, the sum of the primes below
100.

A program is the same language as the prompt. Put one statement on a
line, or several separated by ;. # starts a comment. Blank lines are
skipped. quit stops the file. exact, approx, decimal, fraction, deg,
rad, and easter YEAR work in the file and do not print a mode banner.
A bad line prints path:line: error: ... on stderr and the program
stops with exit status 1. --file and --batch do not also take an
expression, and only one of them can be used. --file=PATH and
--batch=PATH are accepted too.

--file prints every statement, so fn prints defined and $a = 4 prints
4. --batch keeps the same functions and variables but stays quiet. An
assignment or a function definition does not print. A bare expression
does. On a line with several statements, only the last statement can
print, and only when it is not an assignment or a function definition.
$n = 5; $s = 0; while $n > 0 do ($s = $s + $n; $n = $n - 1); $s prints
15.

At the prompt, batch collects a program instead of running each line.
The prompt changes to batch>. run executes that program with the quiet
--batch rules, then returns to >. Functions and variables from the run
stay defined. cancel throws the program away. quit leaves the
calculator. run outside of batch tells you to type batch first.


CHANGELOG
---------

2026-12-24

- Renamed from calc_easter to calc_lang_c89. The easter YEAR command
  is unchanged.
- Renamed from calc_lang_c89 to calcscript.
- limb_grow does not double a capacity past INT_MAX / 2. limb_shl
  refuses a shift that does not fit in an int, and its writes stay
  inside the allocated buffer.
- and and or are logical operators. Nonzero is true and the result
  is 1 or 0. and is tighter than or and both are looser than
  comparisons. The side that cannot change the result is not
  evaluated.
- acos of a value outside -1 to 1 is "error: acos domain". asin
  still says "error: asin domain".
- A variable name is at most 31 characters. A longer name is
  "error: variable name too long".
- hypot(a, b, ...) is the square root of the sum of the squares. It
  takes any number of arguments. hypot(3, 4) is 5.
  hypot(2, 3, 6, 6, 6) is 11. hypot(-5) is 5.
- A large angle is reduced with the full stored value of pi. At 20
  digits, sin(10^400) is right. A larger angle is
  "error: trig argument too large" instead of a wrong result.
- --file PATH (also -f and --file=PATH) loads a saved program and
  runs it. # comments are skipped. A bad line is
  path:line: error: ... and the program stops.
- --batch PATH (also -b and --batch=PATH) runs a saved program
  without echoing setup. Assignments and fn are silent. A bare
  expression prints. On a ; line, only the last statement can print.
- At the prompt, batch collects lines until run, then runs them the
  same quiet way. cancel discards the lines. quit leaves.
- In normal interactive mode, Enter runs the current line. A program
  cannot continue onto the next line. Use batch, or put several
  statements on one line with a semicolon.
- primes.calc sums the primes below 100. --batch primes.calc prints
  1060.

Same arithmetic fixes as calc_c89 and calc_c11:

- Unary minus is looser than ^ and tighter than * and +. -2^2 is -4.
  2^-2^2 is 1/16. (-2)^2 is still 4. -5! is still -120. not calls
  the same unary layer, so not 2^2 is 0.
- In --approx, postfix ! works after parentheses, names, and function
  calls. (3+2)! is 120. sqrt(4)! is 2. ! is factorial only when the
  next character is not =, so 2!=2 is a comparison.
- tan of an odd multiple of a right angle is "error: tan undefined".
  That includes tan(pi/2), tan(3*pi/2), and in degree mode tan(90)
  and tan(270). sin(pi/2) and sin(90) stay 1.
- A negative base with an odd-denominator rational power is real.
  (-8)^(1/3) is -2, (-8)^(2/3) is 4, (-32)^(1/5) is -2,
  (-8)^(-1/3) is -1/2. An even denominator still errors:
  (-4)^(1/2).
