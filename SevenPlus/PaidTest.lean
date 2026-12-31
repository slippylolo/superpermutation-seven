import SevenPlus.Sprint

namespace Seven.Tables
open WholeGate

def economic (c : Code) := Sprint.payable c

def whole (c : Code) := (List.range 138).all (c.scoreTest c.total) && economic c

end Seven.Tables
