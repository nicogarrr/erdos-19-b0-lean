module

public import EFLF3.WeakCut.B0WWWLabel

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Canonical pair of old WWW triples. `true` is the one-point intersection,
`false` is the disjoint case. -/
def B0StdTwoWWW (touch : Bool) : B0SmallFamily :=
  if touch then {{0,1,2},{0,3,4}} else {{0,1,2},{3,4,5}}

/-- The two old WWW triples can be pinned as the standard disjoint or
one-point-intersection pair. No other structure on W is relabeled yet. -/
theorem B0_label_two_WWW {W T V : Finset Point} (hW : W.card = 8)
    (hT : T ⊆ W) (hV : V ⊆ W) (hT3 : T.card = 3) (hV3 : V.card = 3) (hLin : (T ∩ V).card ≤ 1) :
    ∃ (i : Fin 8 ↪ Point) (touch : Bool), (univ : B0SmallSet).map i = W ∧
      (B0StdTwoWWW touch).map (Finset.mapEmbedding i).toEmbedding = {T,V} := by
  classical
  by_cases hD : Disjoint T V
  · obtain ⟨a,b,c,hab,hac,hbc,hT'⟩ := card_eq_three.mp hT3
    obtain ⟨d,e,f,hde,hdf,hef,hV'⟩ := card_eq_three.mp hV3
    have ha : a ∈ T := hT'.symm ▸ mem_insert_self _ _
    have hb : b ∈ T := hT'.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hc : c ∈ T := hT'.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hd : d ∈ V := hV'.symm ▸ mem_insert_self _ _
    have he : e ∈ V := hV'.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hf : f ∈ V := hV'.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hNot {x y : Point} (hx : x ∈ T) (hy : y ∈ V) : x ≠ y := fun H => disjoint_left.mp hD hx (H.symm ▸ hy)
    have hn : [a,b,c,d,e,f].Nodup := by
      simp [hab,hac,hbc,hde,hdf,hef,hNot ha hd,hNot ha he,hNot ha hf,hNot hb hd,hNot hb he,
        hNot hb hf,hNot hc hd,hNot hc he,hNot hc hf]
    have hsub : ∀ x ∈ [a,b,c,d,e,f], x ∈ W := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hT ha
      · exact hT hb
      · exact hT hc
      · exact hV hd
      · exact hV he
      · exact hV hf
    obtain ⟨i,hi,hI⟩ := B0_pin_labels hW [a,b,c,d,e,f] hn hsub
    have h₀ : i 0 = a := hI 0 (by change 0 < 6; decide)
    have h₁ : i 1 = b := hI 1 (by change 1 < 6; decide)
    have h₂ : i 2 = c := hI 2 (by change 2 < 6; decide)
    have h₃ : i 3 = d := hI 3 (by change 3 < 6; decide)
    have h₄ : i 4 = e := hI 4 (by change 4 < 6; decide)
    have h₅ : i 5 = f := hI 5 (by change 5 < 6; decide)
    refine ⟨i,false,hi,?_⟩
    change ({{0,1,2},{3,4,5}} : B0SmallFamily).map (Finset.mapEmbedding i).toEmbedding = {T,V}
    rw [map_insert,map_singleton]
    change ({({0,1,2} : B0SmallSet).map i,({3,4,5} : B0SmallSet).map i} : Finset (Finset Point)) = {T,V}
    simp only [map_insert,map_singleton,h₀,h₁,h₂,h₃,h₄,h₅,hT',hV']
  · obtain ⟨a,ha⟩ : (T ∩ V).Nonempty := ne_empty_iff_nonempty.mp (fun H => hD (disjoint_iff_inter_eq_empty.mpr H))
    have ⟨haT,haV⟩ := mem_inter.mp ha
    have hT' : (T.erase a).card = 2 := by rw [card_erase_of_mem haT,hT3]
    have hV' : (V.erase a).card = 2 := by rw [card_erase_of_mem haV,hV3]
    obtain ⟨b,c,hbc,hBC⟩ := card_eq_two.mp hT'
    obtain ⟨d,e,hde,hDE⟩ := card_eq_two.mp hV'
    have hb : b ∈ T.erase a := hBC.symm ▸ mem_insert_self _ _
    have hc : c ∈ T.erase a := hBC.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hd : d ∈ V.erase a := hDE.symm ▸ mem_insert_self _ _
    have he : e ∈ V.erase a := hDE.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hNot {x y : Point} (hx : x ∈ T.erase a) (hy : y ∈ V.erase a) : x ≠ y := by
      intro H
      subst y
      have h₁ : (T ∩ V).card ≥ ({a,x} : Finset Point).card := card_le_card (insert_subset_iff.mpr
        ⟨ha,singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase hx,mem_of_mem_erase hy⟩)⟩)
      rw [card_pair (mem_erase.mp hx).1.symm] at h₁
      omega
    have hn : [a,b,c,d,e].Nodup := by
      simp [((mem_erase.mp hb).1).symm,((mem_erase.mp hc).1).symm,((mem_erase.mp hd).1).symm,
        ((mem_erase.mp he).1).symm,hbc,hde,hNot hb hd,hNot hb he,hNot hc hd,hNot hc he]
    have hsub : ∀ x ∈ [a,b,c,d,e], x ∈ W := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hT haT
      · exact hT (mem_of_mem_erase hb)
      · exact hT (mem_of_mem_erase hc)
      · exact hV (mem_of_mem_erase hd)
      · exact hV (mem_of_mem_erase he)
    obtain ⟨i,hi,hI⟩ := B0_pin_labels hW [a,b,c,d,e] hn hsub
    have hTa : ({a,b,c} : Finset Point) = T := by rw [← hBC,insert_erase haT]
    have hVa : ({a,d,e} : Finset Point) = V := by rw [← hDE,insert_erase haV]
    have h₀ : i 0 = a := hI 0 (by change 0 < 5; decide)
    have h₁ : i 1 = b := hI 1 (by change 1 < 5; decide)
    have h₂ : i 2 = c := hI 2 (by change 2 < 5; decide)
    have h₃ : i 3 = d := hI 3 (by change 3 < 5; decide)
    have h₄ : i 4 = e := hI 4 (by change 4 < 5; decide)
    refine ⟨i,true,hi,?_⟩
    change ({{0,1,2},{0,3,4}} : B0SmallFamily).map (Finset.mapEmbedding i).toEmbedding = {T,V}
    rw [map_insert,map_singleton]
    change ({({0,1,2} : B0SmallSet).map i,({0,3,4} : B0SmallSet).map i} : Finset (Finset Point)) = {T,V}
    simp only [map_insert,map_singleton,h₀,h₁,h₂,h₃,h₄,hTa,hVa]

/-- Old WWW membership implies W containment, with the original pair-linearity
available among distinct members of the zero-A bin. -/
theorem Pack.WWW_subset_W (P : Pack) (c : Cut) {T : Triple} (hT : T ∈ P.byACard c 0) : T ⊆ c.W := by
  have h0 : (T ∩ c.A).card = 0 := (mem_filter.mp hT).2
  have hI := card_eq_zero.mp h0
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,fun J => ?_⟩
  exact notMem_empty _ (hI ▸ mem_inter.mpr ⟨hx,J⟩)

/-- The cost formula for all WWW lines, in weighted-certificate form. -/
theorem Pack.r_of_weighted_cost (P : Pack) (c : Cut) (S U : Finset Point)
    (hr : P.r c = 0) (hS : S ∈ P.byACard c 3)
    (hU : U ⊆ c.W) (h4 : U.card = 4) :
    P.r (c.retainAndEnter S U (P.pureAAASubset c hS) hU
      (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4) =
      B0ForcedCost (P.byACard c 0) (P.markRed c S) U + (P.markBlue c S |>.filter (· ⊆ U)).card := by
  rw [P.r_of_signedGraph_with_WWW c S U hr hS hU h4]
  unfold B0ForcedCost Pack.retainWWW signedCost
  rw [Nat.add_assoc]

#print axioms B0_label_two_WWW
#print axioms Pack.r_of_weighted_cost

end EFLF3.WeakCut
