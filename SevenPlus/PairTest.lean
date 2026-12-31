import SevenPlus.BridgeGate
import SevenPlus.PairIDs

namespace Seven.Tables

def joins (c : WholeGate.Code) :=
  BridgePrice.gate (Pairs.decode c.score) c c.mixed
end Seven.Tables
