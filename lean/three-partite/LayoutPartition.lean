import Layout
namespace Gamma.Reduction.Layout

theorem partition_eq (I : Instance) :
    List.finRange I.size = (List.finRange I.A).map (src I) ++
      (List.finRange I.A).map (snk I) ++
      (List.finRange (Reduction.total I.middles)).map (mid I) := by
  apply List.ext_getElem
  · simp [Instance.size]; omega
  · intro i hi hj
    apply Fin.ext
    simp only [List.getElem_append,List.getElem_map,List.length_append,List.length_map,
      List.length_finRange,List.getElem_finRange]
    split <;> (try split) <;> simp [src,snk,mid,Fin.cast] <;> omega

theorem partition (I : Instance) :
    (List.finRange I.size).Perm ((List.finRange I.A).map (src I) ++
      (List.finRange I.A).map (snk I) ++ (List.finRange (Reduction.total I.middles)).map (mid I)) :=
  (partition_eq I) ▸ List.Perm.refl _

end Gamma.Reduction.Layout
