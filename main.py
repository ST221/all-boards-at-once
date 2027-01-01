"""Starts solver.py, which finds the sure mines of a file of boards.

Memory that a program touches for the first time is dear in a sandbox, several microseconds a page. So two blocks are
made and dropped first, after which malloc keeps what is freed and hands it out again, and solver.py is compiled one
piece after the other: the compiler then needs room for the largest function only.
"""
import os

bytes(1 << 24)
bytes(4 << 20)
space = {'__name__': '__main__'}
file = os.open(os.path.dirname(os.path.abspath(__file__)) + '/solver.py', os.O_RDONLY)
source = os.read(file, 1 << 20)
os.close(file)
for part in source.split(b'\n\n\n'):       # two empty lines stand between the pieces, and nowhere else
    exec(part, space)
