import StemData
import PagesOrbitP00



import PagesOrbitP01




import PagesOrbitP02




import PagesOrbitP03




import PagesOrbitP04




import PagesOrbitP05




import PagesOrbitP06




import PagesOrbitP07




import PagesOrbitP08




import PagesOrbitP09




namespace Seven.PositiveBridge.High.Orbit
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def ledger32 : List Path := names OrbitP001.flatten
def ledger66 : List Path := names OrbitP002.flatten
def ledger67 : List Path := names OrbitP003.flatten
def ledger33 : List Path := ledger66 ++ ledger67
def ledger16 : List Path := ledger32 ++ ledger33
def ledger34 : List Path := names OrbitP004.flatten
def ledger70 : List Path := names OrbitP005.flatten
def ledger71 : List Path := names OrbitP006.flatten
def ledger35 : List Path := ledger70 ++ ledger71
def ledger17 : List Path := ledger34 ++ ledger35
def ledger8 : List Path := ledger16 ++ ledger17
def ledger36 : List Path := names OrbitP007.flatten
def ledger74 : List Path := names OrbitP008.flatten
def ledger75 : List Path := names OrbitP009.flatten
def ledger37 : List Path := ledger74 ++ ledger75
def ledger18 : List Path := ledger36 ++ ledger37
def ledger38 : List Path := names OrbitP010.flatten
def ledger78 : List Path := names OrbitP011.flatten
def ledger79 : List Path := names OrbitP012.flatten
def ledger39 : List Path := ledger78 ++ ledger79
def ledger19 : List Path := ledger38 ++ ledger39
def ledger9 : List Path := ledger18 ++ ledger19
def ledger4 : List Path := ledger8 ++ ledger9
def ledger40 : List Path := names OrbitP013.flatten
def ledger82 : List Path := names OrbitP014.flatten
def ledger83 : List Path := names OrbitP015.flatten
def ledger41 : List Path := ledger82 ++ ledger83
def ledger20 : List Path := ledger40 ++ ledger41
def ledger42 : List Path := names OrbitP016.flatten
def ledger86 : List Path := names OrbitP017.flatten
def ledger87 : List Path := names OrbitP018.flatten
def ledger43 : List Path := ledger86 ++ ledger87
def ledger21 : List Path := ledger42 ++ ledger43
def ledger10 : List Path := ledger20 ++ ledger21
def ledger44 : List Path := names OrbitP019.flatten
def ledger90 : List Path := names OrbitP020.flatten
def ledger91 : List Path := names OrbitP021.flatten
def ledger45 : List Path := ledger90 ++ ledger91
def ledger22 : List Path := ledger44 ++ ledger45
def ledger46 : List Path := names OrbitP022.flatten
def ledger94 : List Path := names OrbitP023.flatten
def ledger95 : List Path := names OrbitP024.flatten
def ledger47 : List Path := ledger94 ++ ledger95
def ledger23 : List Path := ledger46 ++ ledger47
def ledger11 : List Path := ledger22 ++ ledger23
def ledger5 : List Path := ledger10 ++ ledger11
def ledger2 : List Path := ledger4 ++ ledger5
def ledger48 : List Path := names OrbitP025.flatten
def ledger98 : List Path := names OrbitP026.flatten
def ledger99 : List Path := names OrbitP027.flatten
def ledger49 : List Path := ledger98 ++ ledger99
def ledger24 : List Path := ledger48 ++ ledger49
def ledger50 : List Path := names OrbitP028.flatten
def ledger102 : List Path := names OrbitP029.flatten
def ledger103 : List Path := names OrbitP030.flatten
def ledger51 : List Path := ledger102 ++ ledger103
def ledger25 : List Path := ledger50 ++ ledger51
def ledger12 : List Path := ledger24 ++ ledger25
def ledger52 : List Path := names OrbitP031.flatten
def ledger106 : List Path := names OrbitP032.flatten
def ledger107 : List Path := names OrbitP033.flatten
def ledger53 : List Path := ledger106 ++ ledger107
def ledger26 : List Path := ledger52 ++ ledger53
def ledger54 : List Path := names OrbitP034.flatten
def ledger110 : List Path := names OrbitP035.flatten
def ledger111 : List Path := names OrbitP036.flatten
def ledger55 : List Path := ledger110 ++ ledger111
def ledger27 : List Path := ledger54 ++ ledger55
def ledger13 : List Path := ledger26 ++ ledger27
def ledger6 : List Path := ledger12 ++ ledger13
def ledger56 : List Path := names OrbitP037.flatten
def ledger114 : List Path := names OrbitP038.flatten
def ledger115 : List Path := names OrbitP039.flatten
def ledger57 : List Path := ledger114 ++ ledger115
def ledger28 : List Path := ledger56 ++ ledger57
def ledger58 : List Path := names OrbitP040.flatten
def ledger118 : List Path := names OrbitP041.flatten
def ledger119 : List Path := names OrbitP042.flatten
def ledger59 : List Path := ledger118 ++ ledger119
def ledger29 : List Path := ledger58 ++ ledger59
def ledger14 : List Path := ledger28 ++ ledger29
def ledger60 : List Path := names OrbitP043.flatten
def ledger122 : List Path := names OrbitP044.flatten
def ledger123 : List Path := names OrbitP045.flatten
def ledger61 : List Path := ledger122 ++ ledger123
def ledger30 : List Path := ledger60 ++ ledger61
def ledger124 : List Path := names OrbitP046.flatten
def ledger125 : List Path := names OrbitP047.flatten
def ledger62 : List Path := ledger124 ++ ledger125
def ledger126 : List Path := names OrbitP048.flatten
def ledger127 : List Path := names OrbitP049.flatten
def ledger63 : List Path := ledger126 ++ ledger127
def ledger31 : List Path := ledger62 ++ ledger63
def ledger15 : List Path := ledger30 ++ ledger31
def ledger7 : List Path := ledger14 ++ ledger15
def ledger3 : List Path := ledger6 ++ ledger7
def ledger1 : List Path := ledger2 ++ ledger3
theorem coverage : stems.toList.all (Std.HashSet.ofList ledger1).contains := by native_decide
end Seven.PositiveBridge.High.Orbit
