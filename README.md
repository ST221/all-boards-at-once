# All boards at once

[![make.fun · u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906](https://make.fun/badge/u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906.svg)](https://make.fun/bounty/u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906?utm_source=github&utm_medium=readme&utm_campaign=u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906)
[![rank](https://make.fun/badge/u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906/ST221/all-boards-at-once/rank.svg)](https://make.fun/bounty/u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906)
[![reward](https://make.fun/badge/u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906/ST221/all-boards-at-once/reward.svg)](https://make.fun/bounty/u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906?utm_source=github&utm_medium=readme&utm_campaign=u-zbgdsb-minesweeper-blitz-fastest-exact-solver-in-d42a3906)

For each minesweeper board of a file: the covered cells that are mines in every placement that fits, or IMPOSSIBLE. Python 3.13, standard library, one file.

1. Boards of like width stand one below another in long whole numbers, one bit a cell. The rule of one digit and the rule of two digits run on all of them together.
2. Of two cells with the same digits round them, one of which wants a single mine, one is left out: it does not matter which of the two is the mine.
3. A digit whose own cells can make up for any filling of the cells it shares says nothing about the rest, so it is taken out, again on all boards together.
4. What is left is settled board by board with a table of fillings: a whole number with one bit for each way to fill up to eleven cells. Each digit strikes out what it forbids with one AND. Boards with more cells give places back as they go and are walked a second time from the end.

The bit planes come from the text, and go back to one byte a place, by turning squares of 8 x 8 bits over their diagonal, all squares at once in one long number. One large block of memory is made and dropped at the start, after which the C library keeps freed memory for reuse instead of handing it back.

The program ends with `os._exit(0)` once the answer file is written and closed, which skips Python's own tidying up.

Run: `MAKEFUN_INPUT_DIR=in MAKEFUN_OUTPUT_DIR=out python3.13 main.py`
