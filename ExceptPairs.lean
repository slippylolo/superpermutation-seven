import ExceptGoals
import ThirdBase
import PagesThird00



import PagesThird01



import PagesThird02



import PagesThird03



import PagesThird04



import PagesThird05



import PagesThird06



import PagesThird07




namespace Seven.Except
def selected := (((((idx001 ++ idx002) ++ (idx003 ++ idx004)) ++ ((idx005 ++ idx006) ++ (idx007 ++ idx008))) ++ (((idx009 ++ idx010) ++ (idx011 ++ idx012)) ++ ((idx013 ++ idx014) ++ (idx015 ++ idx016)))) ++ ((((idx017 ++ idx018) ++ (idx019 ++ idx020)) ++ ((idx021 ++ idx022) ++ (idx023 ++ idx024))) ++ (((idx025 ++ idx026) ++ (idx027 ++ idx028)) ++ ((idx029 ++ idx030) ++ (idx031 ++ idx032)))))
private theorem prepared : GoodList selected := (GoodList.join (GoodList.join (GoodList.join (GoodList.join (GoodList.join verified001 verified002) (GoodList.join verified003 verified004)) (GoodList.join (GoodList.join verified005 verified006) (GoodList.join verified007 verified008))) (GoodList.join (GoodList.join (GoodList.join verified009 verified010) (GoodList.join verified011 verified012)) (GoodList.join (GoodList.join verified013 verified014) (GoodList.join verified015 verified016)))) (GoodList.join (GoodList.join (GoodList.join (GoodList.join verified017 verified018) (GoodList.join verified019 verified020)) (GoodList.join (GoodList.join verified021 verified022) (GoodList.join verified023 verified024))) (GoodList.join (GoodList.join (GoodList.join verified025 verified026) (GoodList.join verified027 verified028)) (GoodList.join (GoodList.join verified029 verified030) (GoodList.join verified031 verified032)))))
theorem allIncluded : outstanding.all (fun i => selected.contains i)=true := by native_decide
theorem pairsOK : PairsOK := by
  apply fromOriginal originalOK
  intro i m
  exact prepared i (List.contains_iff_mem.mp (List.all_eq_true.mp allIncluded i m))
end Seven.Except
