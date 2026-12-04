module

public import PaperLib.Topology.BooleanSpace.TrimIsomorphism
public import PaperLib.Topology.BooleanSpace.PartitionExistence

import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.DerivedSet

/-!
# P-Homeomorphism API and Orbit Transitivity on Trim Partitions

Basic algebraic and topological invariance API for `IsPosetHomeomorph`, together with the
orbit-transitivity theorem for trim `PosetPartition`s on second-countable Boolean spaces, proved
under standard Lean axioms: two points lie in the same `P`-automorphism orbit if and only if they
share the same `trimIdeal`.

## Main declarations

Inside `TopologicalSpace.PosetPartition`:
- `IsPosetHomeomorph.eq_mapHomeomorph`, `IsPosetHomeomorph.refl`, `IsPosetHomeomorph.symm`,
  `IsPosetHomeomorph.trans`, `IsPosetHomeomorph.apply_mem_part_iff`,
  `IsPosetHomeomorph.type_image`, `IsPosetHomeomorph.isTrimSet_iff`,
  `IsPosetHomeomorph.trimIdeal_eq`, `IsPosetHomeomorph.isCompact_closure_partUnion_iff`,
  `IsPosetHomeomorph.isCompact_closure_part_iff`, `IsPosetHomeomorph.ncard_part`: algebraic and
  topological invariance properties of `P`-homeomorphisms.
- `IsTrim.exists_isPosetHomeomorph_apply_eq`, `IsTrim.trimIdeal_eq_iff_exists_isPosetHomeomorph`:
  two points in a trim `P`-partition of a second-countable Boolean space lie in the same
  `P`-homeomorphism orbit if and only if they have the same `trimIdeal`.
-/

public section

universe u v w

namespace TopologicalSpace.PosetPartition

open PaperLib (IsBooleanSpace)
open scoped PaperLib

section PosetHomeomorphAPI

variable {W : Type u} {P : Type v} {Z : Type w}
  [TopologicalSpace W] [Order.PosetOrder P] [TopologicalSpace Z]

/-- A `P`-homeomorphism identifies `Y` with the homeomorphic pushforward `X.mapHomeomorph e`. -/
theorem IsPosetHomeomorph.eq_mapHomeomorph {X : PosetPartition W P} {Y : PosetPartition Z P}
    {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) : Y = X.mapHomeomorph e :=
  PosetPartition.ext (funext fun p ↦ by
    rw [mapHomeomorph_part]
    exact (isPosetHomeomorph_iff.mp h p).symm)

/-- The identity homeomorphism is a `P`-homeomorphism. -/
theorem IsPosetHomeomorph.refl (X : PosetPartition W P) :
    X.IsPosetHomeomorph X (Homeomorph.refl W) :=
  isPosetHomeomorph_iff.mpr fun p ↦ Set.image_id (X.part p)

/-- Inversion preserves `IsPosetHomeomorph`. -/
theorem IsPosetHomeomorph.symm {X : PosetPartition W P} {Y : PosetPartition Z P} {e : W ≃ₜ Z}
    (h : X.IsPosetHomeomorph Y e) : Y.IsPosetHomeomorph X e.symm :=
  isPosetHomeomorph_iff.mpr fun p ↦ by
    rw [← isPosetHomeomorph_iff.mp h p, ← Set.image_comp]
    simp

/-- Composition preserves `IsPosetHomeomorph`. -/
theorem IsPosetHomeomorph.trans {W' : Type*} [TopologicalSpace W']
    {X : PosetPartition W P} {Y : PosetPartition Z P} {U : PosetPartition W' P}
    {e₁ : W ≃ₜ Z} {e₂ : Z ≃ₜ W'}
    (h₁ : X.IsPosetHomeomorph Y e₁) (h₂ : Y.IsPosetHomeomorph U e₂) :
    X.IsPosetHomeomorph U (e₁.trans e₂) :=
  isPosetHomeomorph_iff.mpr fun p ↦ by
    change (e₂ ∘ e₁) '' X.part p = U.part p
    rw [Set.image_comp, isPosetHomeomorph_iff.mp h₁ p, isPosetHomeomorph_iff.mp h₂ p]

/-- Pointwise part preservation under a `P`-homeomorphism. -/
theorem IsPosetHomeomorph.apply_mem_part_iff {X : PosetPartition W P} {Y : PosetPartition Z P}
    {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) {w : W} {p : P} :
    e w ∈ Y.part p ↔ w ∈ X.part p := by
  rw [← isPosetHomeomorph_iff.mp h p, e.injective.mem_set_image]

/-- A `P`-homeomorphism preserves partition types of subsets. -/
theorem IsPosetHomeomorph.type_image {X : PosetPartition W P} {Y : PosetPartition Z P}
    {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) (S : Set W) :
    Y.type (e '' S) = X.type S := by
  ext p
  simp only [mem_type, ← isPosetHomeomorph_iff.mp h p, ← Set.image_inter e.injective,
    Set.image_nonempty]

/-- A `P`-homeomorphism preserves and reflects `p`-trim compact-open subsets. -/
theorem IsPosetHomeomorph.isTrimSet_iff {X : PosetPartition W P} {Y : PosetPartition Z P}
    {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) (p : P) (A : CompactOpens W) :
    Y.IsTrimSet p (CompactOpens.mapHomeomorph e A) ↔ X.IsTrimSet p A := by
  rw [h.eq_mapHomeomorph, mapHomeomorph_isTrimSet_iff]
  have hA : CompactOpens.mapHomeomorph e.symm (CompactOpens.mapHomeomorph e A) = A := by
    ext w
    simp
  rw [hA]

/-- A `P`-homeomorphism preserves trim-type ideals of points. -/
theorem IsPosetHomeomorph.trimIdeal_eq [IsBooleanSpace W] [IsBooleanSpace Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim) {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) (w : W) :
    Y.trimIdeal hY (e w) = X.trimIdeal hX w := by
  ext p
  simp only [Order.PosetOrder.Ideal.mem_coe, mem_trimIdeal, mem_trimTypeSet]
  refine ⟨fun ⟨B, hwB, hBt⟩ ↦ ?_, fun ⟨A, hwA, hAt⟩ ↦ ?_⟩
  · refine ⟨CompactOpens.mapHomeomorph e.symm B, ?_, (h.symm.isTrimSet_iff p B).mpr hBt⟩
    change w ∈ (CompactOpens.mapHomeomorph e.symm B : Set W)
    rw [CompactOpens.coe_mapHomeomorph]
    exact ⟨e w, hwB, e.symm_apply_apply w⟩
  · refine ⟨CompactOpens.mapHomeomorph e A, ?_, (h.isTrimSet_iff p A).mpr hAt⟩
    change e w ∈ (CompactOpens.mapHomeomorph e A : Set Z)
    rw [CompactOpens.coe_mapHomeomorph]
    exact ⟨w, hwA, rfl⟩

/-- Compactness of part-union closures is preserved by `P`-homeomorphisms. -/
theorem IsPosetHomeomorph.isCompact_closure_partUnion_iff {X : PosetPartition W P}
    {Y : PosetPartition Z P} {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) (N : Set P) :
    IsCompact (closure (Y.partUnion N)) ↔ IsCompact (closure (X.partUnion N)) := by
  rw [h.eq_mapHomeomorph, mapHomeomorph_isCompact_closure_partUnion_iff]

/-- Compactness of single-part closures is preserved by `P`-homeomorphisms. -/
theorem IsPosetHomeomorph.isCompact_closure_part_iff {X : PosetPartition W P}
    {Y : PosetPartition Z P} {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) (p : P) :
    IsCompact (closure (Y.part p)) ↔ IsCompact (closure (X.part p)) := by
  rw [h.eq_mapHomeomorph, mapHomeomorph_isCompact_closure_part_iff]

/-- Part cardinalities `Set.ncard` are preserved by `P`-homeomorphisms. -/
theorem IsPosetHomeomorph.ncard_part {X : PosetPartition W P} {Y : PosetPartition Z P}
    {e : W ≃ₜ Z} (h : X.IsPosetHomeomorph Y e) (p : P) :
    (Y.part p).ncard = (X.part p).ncard := by
  rw [h.eq_mapHomeomorph, mapHomeomorph_ncard_part]

end PosetHomeomorphAPI

section OrbitTransitivity

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

private lemma compactOpens_disjoint_coe [T2Space W] {A B : CompactOpens W}
    (h : Disjoint A B) : Disjoint (A : Set W) (B : Set W) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have hbot : A ⊓ B = ⊥ := disjoint_iff.mp h
  simpa using congrArg (fun K : CompactOpens W ↦ (K : Set W)) hbot

private lemma exists_disjoint_compactOpens_nhds [IsBooleanSpace W] {w z : W} (hne : w ≠ z) :
    ∃ U V : CompactOpens W, w ∈ (U : Set W) ∧ z ∈ (V : Set W) ∧ Disjoint U V := by
  obtain ⟨U, hwU, hUz⟩ :=
    IsBooleanSpace.exists_compactOpens_subset isClosed_singleton.isOpen_compl hne
  have hzUc : z ∈ (U : Set W)ᶜ := fun hzU ↦ hUz hzU rfl
  obtain ⟨V, hzV, hVU⟩ :=
    IsBooleanSpace.exists_compactOpens_subset U.isCompact.isClosed.isOpen_compl hzUc
  refine ⟨U, V, hwU, hzV, disjoint_iff.mpr (CompactOpens.ext ?_)⟩
  ext x
  simp only [CompactOpens.coe_inf, CompactOpens.coe_bot, Set.mem_inter_iff,
    Set.mem_empty_iff_false, iff_false]
  exact fun ⟨hxU, hxV⟩ ↦ hVU hxV hxU

private lemma continuousAt_of_eqOn_open
    {O : Set W} (hO : IsOpen O) {x : W} (hx : x ∈ O) {φ : W → W} {L : Set W}
    (f : ↥O → ↥L) (hf : Continuous f) (heq : ∀ y (hy : y ∈ O), φ y = (f ⟨y, hy⟩).1) :
    ContinuousAt φ x := by
  have hcon : ContinuousOn φ O := continuousOn_iff_continuous_domRestrict.mpr <| by
    have hsub : Continuous (fun y : ↥O ↦ (f y).1) := continuous_subtype_val.comp hf
    convert hsub using 1
    ext ⟨y, hy⟩
    exact heq y hy
  exact hcon.continuousAt (hO.mem_nhds hx)

private noncomputable def homeomorph_of_swap_clopens [T2Space W]
    (A B : CompactOpens W) (hdisj : Disjoint A B) (ψ : (A : Set W) ≃ₜ (B : Set W)) :
    W ≃ₜ W := by
  classical
  let φ : W → W := fun x ↦
    if hxA : x ∈ (A : Set W) then (ψ ⟨x, hxA⟩).1
    else if hxB : x ∈ (B : Set W) then (ψ.symm ⟨x, hxB⟩).1
    else x
  have hAB : Disjoint (A : Set W) (B : Set W) := compactOpens_disjoint_coe hdisj
  have hinv : Function.Involutive φ := by
    intro x
    by_cases hxA : x ∈ (A : Set W)
    · have hψB : (ψ ⟨x, hxA⟩).1 ∈ (B : Set W) := (ψ ⟨x, hxA⟩).2
      have hψnA : (ψ ⟨x, hxA⟩).1 ∉ (A : Set W) := Set.disjoint_right.mp hAB hψB
      simp only [φ, hxA, ↓reduceDIte, hψnA, hψB]
      change (ψ.symm (ψ ⟨x, hxA⟩)).1 = x
      rw [ψ.symm_apply_apply]
    · by_cases hxB : x ∈ (B : Set W)
      · have hψA : (ψ.symm ⟨x, hxB⟩).1 ∈ (A : Set W) := (ψ.symm ⟨x, hxB⟩).2
        simp only [φ, hxA, ↓reduceDIte, hxB, hψA]
        change (ψ (ψ.symm ⟨x, hxB⟩)).1 = x
        rw [ψ.apply_symm_apply]
      · simp only [φ, hxA, hxB, ↓reduceDIte]
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxA : x ∈ (A : Set W)
    · exact continuousAt_of_eqOn_open A.isOpen hxA ψ ψ.continuous fun y hy ↦ by
        simp only [φ, hy, ↓reduceDIte]
    · by_cases hxB : x ∈ (B : Set W)
      · exact continuousAt_of_eqOn_open B.isOpen hxB ψ.symm ψ.symm.continuous fun y hy ↦ by
          have hyA : y ∉ (A : Set W) := Set.disjoint_right.mp hAB hy
          simp only [φ, hyA, hy, ↓reduceDIte]
      · let O : Set W := ((A ⊔ B : CompactOpens W) : Set W)ᶜ
        have hOo : IsOpen O := (A ⊔ B).isCompact.isClosed.isOpen_compl
        have hxO : x ∈ O := fun h ↦
          (h : x ∈ (A : Set W) ∪ (B : Set W)).elim hxA hxB
        have heq : φ =ᶠ[nhds x] id := Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, hOo.mem_nhds hxO,
          fun y hy ↦ by
            have hyA : y ∉ (A : Set W) := fun h ↦ hy (Or.inl h)
            have hyB : y ∉ (B : Set W) := fun h ↦ hy (Or.inr h)
            simp only [φ, hyA, hyB, ↓reduceDIte, id_eq]⟩
        rw [continuousAt_congr heq]
        exact continuousAt_id
  exact
    { toFun := φ
      invFun := φ
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hcont
      continuous_invFun := hcont }

private lemma homeomorph_of_swap_clopens_apply_left [T2Space W]
    (A B : CompactOpens W) (hdisj : Disjoint A B) (ψ : (A : Set W) ≃ₜ (B : Set W))
    {x : W} (hxA : x ∈ (A : Set W)) :
    homeomorph_of_swap_clopens A B hdisj ψ x = (ψ ⟨x, hxA⟩).1 := by
  classical
  change (if hx : x ∈ (A : Set W) then (ψ ⟨x, hx⟩).1
    else if hxB : x ∈ (B : Set W) then (ψ.symm ⟨x, hxB⟩).1 else x) = (ψ ⟨x, hxA⟩).1
  simp only [hxA, ↓reduceDIte]

private lemma homeomorph_of_swap_clopens_isPosetHomeomorph [T2Space W]
    (X : PosetPartition W P) (A B : CompactOpens W) (hdisj : Disjoint A B)
    (ψ : (A : Set W) ≃ₜ (B : Set W))
    (hψ : ∀ (x : (A : Set W)) (p : P), (ψ x : W) ∈ X.part p ↔ (x : W) ∈ X.part p) :
    X.IsPosetHomeomorph X (homeomorph_of_swap_clopens A B hdisj ψ) := by
  classical
  have hmem : ∀ (x : W) (p : P),
      homeomorph_of_swap_clopens A B hdisj ψ x ∈ X.part p ↔ x ∈ X.part p := by
    intro x p
    change (if hxA : x ∈ (A : Set W) then (ψ ⟨x, hxA⟩).1
      else if hxB : x ∈ (B : Set W) then (ψ.symm ⟨x, hxB⟩).1 else x) ∈ X.part p ↔ x ∈ X.part p
    by_cases hxA : x ∈ (A : Set W)
    · simp only [hxA, ↓reduceDIte]
      exact hψ ⟨x, hxA⟩ p
    · by_cases hxB : x ∈ (B : Set W)
      · simp only [hxA, hxB, ↓reduceDIte]
        have h := hψ (ψ.symm ⟨x, hxB⟩) p
        rw [ψ.apply_symm_apply] at h
        exact h.symm
      · simp only [hxA, hxB, ↓reduceDIte]
  refine isPosetHomeomorph_iff.mpr fun p ↦ Set.ext fun y ↦ ?_
  refine ⟨?_, fun hyp ↦ ⟨(homeomorph_of_swap_clopens A B hdisj ψ) y, (hmem y p).mpr hyp, ?_⟩⟩
  · rintro ⟨x, hxp, rfl⟩
    exact (hmem x p).mpr hxp
  · exact (homeomorph_of_swap_clopens A B hdisj ψ).apply_symm_apply y

private lemma antitone_compactOpens_le
    {U : ℕ → CompactOpens W} (hanti : ∀ n : ℕ, U (n + 1) ≤ U n)
    {m n : ℕ} (hmn : m ≤ n) : U n ≤ U m := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hmn with hmk | rfl
    · exact (hanti k).trans (ih hmk)
    · exact le_rfl

private lemma nhds_compactOpens_inter_eq_singleton [T2Space W] {U : ℕ → CompactOpens W}
    (hanti : ∀ n : ℕ, U (n + 1) ≤ U n) {w : W} (hinter : (⋂ n : ℕ, (U n : Set W)) = {w})
    {O : Set W} (hOo : IsOpen O) (hwO : w ∈ O) :
    ∃ k : ℕ, (U k : Set W) ⊆ O := by
  by_contra hnone
  push Not at hnone
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ (U k : Set W) \ O)
    (fun k ↦ Set.sdiff_subset_sdiff_left (hanti k))
    (fun k ↦ Set.sdiff_nonempty.mpr (hnone k))
    ((U 0).isCompact.diff hOo)
    (fun k ↦ (U k).isCompact.isClosed.sdiff hOo)
  have hy_inter : y ∈ ⋂ n : ℕ, (U n : Set W) :=
    Set.mem_iInter.mpr fun k ↦ (Set.mem_iInter.mp hy k).1
  rw [hinter, Set.mem_singleton_iff] at hy_inter
  exact (Set.mem_iInter.mp hy 0).2 (hy_inter ▸ hwO)

private lemma iInter_eq_singleton_of_split_enum [IsBooleanSpace W]
    (B_enum : ℕ → CompactOpens W) (hsurj : Function.Surjective B_enum)
    {U : ℕ → CompactOpens W} {w : W} (hwU : ∀ n : ℕ, w ∈ (U n : Set W))
    (hsplit : ∀ n : ℕ, U (n + 1) ≤ B_enum n ∨ Disjoint (U (n + 1) : Set W) (B_enum n : Set W)) :
    (⋂ n : ℕ, (U n : Set W)) = {w} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; exact Set.mem_iInter.mpr hwU⟩
  by_contra hne
  obtain ⟨B, hwB, hBx⟩ :=
    IsBooleanSpace.exists_compactOpens_subset isClosed_singleton.isOpen_compl (Ne.symm hne)
  obtain ⟨n, rfl⟩ := hsurj B
  rcases hsplit n with hle | hdisj
  · exact hBx (hle (Set.mem_iInter.mp hx (n + 1))) rfl
  · exact Set.disjoint_left.mp hdisj (hwU (n + 1)) hwB

private noncomputable def homeomorph_of_nested_involution [T2Space W]
    (X : PosetPartition W P) (w z : W) (hne : w ≠ z)
    (U V P_seq Q_seq : ℕ → CompactOpens W)
    (hU_anti : ∀ n, U (n + 1) ≤ U n) (hV_anti : ∀ n, V (n + 1) ≤ V n)
    (hwU : ∀ n, w ∈ (U n : Set W)) (hzV : ∀ n, z ∈ (V n : Set W))
    (hUV_disj : Disjoint (U 0) (V 0))
    (hU_inter : (⋂ n, (U n : Set W)) = {w}) (hV_inter : (⋂ n, (V n : Set W)) = {z})
    (hPU : ∀ m, P_seq m ≤ U 0) (hQV : ∀ m, Q_seq m ≤ V 0)
    (hwP : ∀ m, w ∉ (P_seq m : Set W)) (hzQ : ∀ m, z ∉ (Q_seq m : Set W))
    (hP_disj : Pairwise fun m n ↦ Disjoint (P_seq m) (P_seq n))
    (hQ_disj : Pairwise fun m n ↦ Disjoint (Q_seq m) (Q_seq n))
    (ψ : ∀ m : ℕ, (P_seq m : Set W) ≃ₜ (Q_seq m : Set W))
    (hψ_part : ∀ (m : ℕ) (x : (P_seq m : Set W)) (s : P),
      (ψ m x : W) ∈ X.part s ↔ (x : W) ∈ X.part s)
    (hwz_part : ∀ s : P, w ∈ X.part s ↔ z ∈ X.part s)
    (hnearU : ∀ k : ℕ, ∃ K : ℕ,
      ∀ x ∈ (U K : Set W), x ≠ w → ∃ m, x ∈ (P_seq m : Set W) ∧ Q_seq m ≤ V k)
    (hnearV : ∀ k : ℕ, ∃ K : ℕ,
      ∀ x ∈ (V K : Set W), x ≠ z → ∃ m, x ∈ (Q_seq m : Set W) ∧ P_seq m ≤ U k)
    (hfixed_open : IsOpen {x : W | x ≠ w ∧ x ≠ z ∧
      (∀ m, x ∉ (P_seq m : Set W)) ∧ (∀ m, x ∉ (Q_seq m : Set W))}) :
    {φ : W ≃ₜ W // X.IsPosetHomeomorph X φ ∧ φ w = z} := by
  classical
  have hUV : Disjoint (U 0 : Set W) (V 0 : Set W) := compactOpens_disjoint_coe hUV_disj
  have hP_coe : Pairwise fun m n ↦ Disjoint (P_seq m : Set W) (P_seq n : Set W) :=
    fun _ _ h ↦ compactOpens_disjoint_coe (hP_disj h)
  have hQ_coe : Pairwise fun m n ↦ Disjoint (Q_seq m : Set W) (Q_seq n : Set W) :=
    fun _ _ h ↦ compactOpens_disjoint_coe (hQ_disj h)
  have hz_not_U0 : z ∉ (U 0 : Set W) := Set.disjoint_right.mp hUV (hzV 0)
  have hw_not_V0 : w ∉ (V 0 : Set W) := Set.disjoint_left.mp hUV (hwU 0)
  have hP_disj_Q : ∀ m n, Disjoint (P_seq m : Set W) (Q_seq n : Set W) :=
    fun m n ↦ hUV.mono (hPU m) (hQV n)
  let φ : W → W := fun x ↦
    if x = w then z
    else if x = z then w
    else if hP : ∃ m, x ∈ (P_seq m : Set W) then
      (ψ (Classical.choose hP) ⟨x, Classical.choose_spec hP⟩).1
    else if hQ : ∃ m, x ∈ (Q_seq m : Set W) then
      ((ψ (Classical.choose hQ)).symm ⟨x, Classical.choose_spec hQ⟩).1
    else x
  have hφ_w : φ w = z := by simp [φ]
  have hφ_z : φ z = w := by simp [φ, hne.symm]
  have hφ_P : ∀ {m : ℕ} {x : W} (hx : x ∈ (P_seq m : Set W)), φ x = (ψ m ⟨x, hx⟩).1 := by
    intro m x hx
    have hxw : x ≠ w := fun h ↦ hwP m (h ▸ hx)
    have hxz : x ≠ z := fun h ↦ hz_not_U0 (h ▸ hPU m hx)
    have hP : ∃ k, x ∈ (P_seq k : Set W) := ⟨m, hx⟩
    have hm : Classical.choose hP = m := by
      by_contra hc
      exact Set.disjoint_left.mp (hP_coe hc) (Classical.choose_spec hP) hx
    simp only [φ, hxw, ↓reduceDIte, hxz, hP]
    subst hm
    rfl
  have hφ_Q : ∀ {m : ℕ} {x : W} (hx : x ∈ (Q_seq m : Set W)),
      φ x = ((ψ m).symm ⟨x, hx⟩).1 := by
    intro m x hx
    have hxw : x ≠ w := fun h ↦ hw_not_V0 (h ▸ hQV m hx)
    have hxz : x ≠ z := fun h ↦ hzQ m (h ▸ hx)
    have hnP : ¬ ∃ k, x ∈ (P_seq k : Set W) := fun ⟨k, hxk⟩ ↦
      Set.disjoint_left.mp (hP_disj_Q k m) hxk hx
    have hQ : ∃ k, x ∈ (Q_seq k : Set W) := ⟨m, hx⟩
    have hm : Classical.choose hQ = m := by
      by_contra hc
      exact Set.disjoint_left.mp (hQ_coe hc) (Classical.choose_spec hQ) hx
    simp only [φ, hxw, ↓reduceDIte, hxz, hnP, hQ]
    subst hm
    rfl
  have hφ_fixed : ∀ {x : W}, x ≠ w → x ≠ z →
      (∀ m, x ∉ (P_seq m : Set W)) → (∀ m, x ∉ (Q_seq m : Set W)) → φ x = x := by
    intro x hxw hxz hnP hnQ
    simp only [φ, hxw, ↓reduceIte, hxz, hnP, exists_false, ↓reduceDIte, hnQ]
  have hinv : Function.Involutive φ := by
    intro x
    by_cases hxw : x = w
    · subst hxw; rw [hφ_w, hφ_z]
    · by_cases hxz : x = z
      · subst hxz; rw [hφ_z, hφ_w]
      · by_cases hP : ∃ m, x ∈ (P_seq m : Set W)
        · obtain ⟨m, hxm⟩ := hP
          rw [hφ_P hxm, hφ_Q (ψ m ⟨x, hxm⟩).2]
          change ((ψ m).symm (ψ m ⟨x, hxm⟩)).1 = x
          rw [(ψ m).symm_apply_apply]
        · by_cases hQ : ∃ m, x ∈ (Q_seq m : Set W)
          · obtain ⟨m, hxm⟩ := hQ
            rw [hφ_Q hxm, hφ_P ((ψ m).symm ⟨x, hxm⟩).2]
            change (ψ m ((ψ m).symm ⟨x, hxm⟩)).1 = x
            rw [(ψ m).apply_symm_apply]
          · push Not at hP hQ
            rw [hφ_fixed hxw hxz hP hQ, hφ_fixed hxw hxz hP hQ]
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxw : x = w
    · rw [hxw]
      refine continuousAt_def.mpr fun N hN ↦ ?_
      rw [hφ_w] at hN
      obtain ⟨O, hON, hOo, hzO⟩ := mem_nhds_iff.mp hN
      obtain ⟨k, hkO⟩ := nhds_compactOpens_inter_eq_singleton hV_anti hV_inter hOo hzO
      obtain ⟨K, hK⟩ := hnearU k
      refine Filter.mem_of_superset ((U K).isOpen.mem_nhds (hwU K)) fun y hyK ↦ hON (hkO ?_)
      by_cases hyw : y = w
      · rw [hyw, hφ_w]; exact hzV k
      · obtain ⟨m, hym, hmV⟩ := hK y hyK hyw
        rw [hφ_P hym]
        exact hmV (ψ m ⟨y, hym⟩).2
    · by_cases hxz : x = z
      · rw [hxz]
        refine continuousAt_def.mpr fun N hN ↦ ?_
        rw [hφ_z] at hN
        obtain ⟨O, hON, hOo, hwO⟩ := mem_nhds_iff.mp hN
        obtain ⟨k, hkO⟩ := nhds_compactOpens_inter_eq_singleton hU_anti hU_inter hOo hwO
        obtain ⟨K, hK⟩ := hnearV k
        refine Filter.mem_of_superset ((V K).isOpen.mem_nhds (hzV K)) fun y hyK ↦ hON (hkO ?_)
        by_cases hyz : y = z
        · rw [hyz, hφ_z]; exact hwU k
        · obtain ⟨m, hym, hmU⟩ := hK y hyK hyz
          rw [hφ_Q hym]
          exact hmU ((ψ m).symm ⟨y, hym⟩).2
      · by_cases hP : ∃ m, x ∈ (P_seq m : Set W)
        · obtain ⟨m, hxm⟩ := hP
          exact continuousAt_of_eqOn_open (P_seq m).isOpen hxm (ψ m) (ψ m).continuous
            fun y hy ↦ hφ_P hy
        · by_cases hQ : ∃ m, x ∈ (Q_seq m : Set W)
          · obtain ⟨m, hxm⟩ := hQ
            exact continuousAt_of_eqOn_open (Q_seq m).isOpen hxm (ψ m).symm
              (ψ m).symm.continuous fun y hy ↦ hφ_Q hy
          · push Not at hP hQ
            let F : Set W := {y : W | y ≠ w ∧ y ≠ z ∧
              (∀ m, y ∉ (P_seq m : Set W)) ∧ (∀ m, y ∉ (Q_seq m : Set W))}
            have hxF : x ∈ F := ⟨hxw, hxz, hP, hQ⟩
            have heq : φ =ᶠ[nhds x] id := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨F, hfixed_open.mem_nhds hxF,
                fun y hy ↦ hφ_fixed hy.1 hy.2.1 hy.2.2.1 hy.2.2.2⟩
            rw [continuousAt_congr heq]
            exact continuousAt_id
  let e : W ≃ₜ W :=
    { toFun := φ
      invFun := φ
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hcont
      continuous_invFun := hcont }
  have he_part : ∀ (x : W) (s : P), e x ∈ X.part s ↔ x ∈ X.part s := by
    intro x s
    change φ x ∈ X.part s ↔ x ∈ X.part s
    by_cases hxw : x = w
    · rw [hxw, hφ_w, hwz_part s]
    · by_cases hxz : x = z
      · rw [hxz, hφ_z, hwz_part s]
      · by_cases hP : ∃ m, x ∈ (P_seq m : Set W)
        · obtain ⟨m, hxm⟩ := hP
          rw [hφ_P hxm]
          exact hψ_part m ⟨x, hxm⟩ s
        · by_cases hQ : ∃ m, x ∈ (Q_seq m : Set W)
          · obtain ⟨m, hxm⟩ := hQ
            rw [hφ_Q hxm]
            have h := hψ_part m ((ψ m).symm ⟨x, hxm⟩) s
            rw [(ψ m).apply_symm_apply] at h
            exact h.symm
          · push Not at hP hQ
            rw [hφ_fixed hxw hxz hP hQ]
  refine ⟨e, isPosetHomeomorph_iff.mpr fun s ↦ Set.ext fun y ↦ ?_, hφ_w⟩
  refine ⟨fun ⟨x, hxs, hxy⟩ ↦ hxy ▸ (he_part x s).mpr hxs, fun hys ↦ ?_⟩
  exact ⟨e y, (he_part y s).mpr hys, e.apply_symm_apply y⟩

private lemma pairwise_disjoint_diff_chain [T2Space W]
    {U : ℕ → CompactOpens W} (hsub : ∀ {m n : ℕ}, m ≤ n → U n ≤ U m)
    {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (U k₁ \ U (k₁ + 1)) (U k₂ \ U (k₂ + 1)) := by
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · exact disjoint_sdiff_self_left.mono_right (sdiff_le.trans (hsub (Nat.succ_le_of_lt hlt)))
  · exact disjoint_sdiff_self_right.mono_left (sdiff_le.trans (hsub (Nat.succ_le_of_lt hlt)))

private lemma exists_sdiff_of_iInter_eq_singleton
    {U : ℕ → CompactOpens W} (hsub : ∀ {m n : ℕ}, m ≤ n → U n ≤ U m)
    {w : W} (hinter : (⋂ n, (U n : Set W)) = {w})
    {k : ℕ} {x : W} (hx : x ∈ (U k : Set W)) (hxw : x ≠ w) :
    ∃ j : ℕ, k ≤ j ∧ x ∈ (U j : Set W) ∧ x ∉ (U (j + 1) : Set W) := by
  classical
  have hex : ∃ n : ℕ, x ∉ (U n : Set W) := by
    by_contra hall; push Not at hall
    exact hxw (Set.mem_singleton_iff.mp (hinter ▸ Set.mem_iInter.mpr hall))
  let n := Nat.find hex
  have hnpos : k < n := by
    by_contra hle; exact Nat.find_spec hex (hsub (Nat.le_of_not_gt hle) hx)
  obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hnpos)
  have hjn : j < Nat.find hex := by
    change j < n
    rw [hj_eq]
    exact Nat.lt_succ_self j
  have hxj : x ∈ (U j : Set W) := by
    by_contra hnot; exact Nat.find_min hex hjn hnot
  have hxjn : x ∉ (U (j + 1) : Set W) := by
    have hspec := Nat.find_spec hex
    change x ∉ (U n : Set W) at hspec
    rwa [hj_eq, Nat.succ_eq_add_one] at hspec
  exact ⟨j, Nat.lt_succ_iff.mp (hj_eq ▸ hnpos), hxj, hxjn⟩

private lemma exists_isPosetHomeomorph_apply_eq_refl
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) {p : P} (hp : p < p)
    {w z : W} (hne : w ≠ z) (hw : w ∈ X.part p) (hz : z ∈ X.part p) :
    ∃ φ : W ≃ₜ W, X.IsPosetHomeomorph X φ ∧ φ w = z := by
  classical
  have _ : Countable (CompactOpens W) := _root_.IsBooleanSpace.instCountableCompactOpens W
  obtain ⟨B_enum, hsurj⟩ := exists_surjective_nat (CompactOpens W)
  obtain ⟨O_U, O_V, hwOU, hzOV, hUV0⟩ := exists_disjoint_compactOpens_nhds hne
  obtain ⟨A_U0, hwAU0, hAU0⟩ :=
    mem_trimTypeSet.mp ((isClean_iff_of_mem_part hw).mp (allClean_iff.mp (isTrim_iff.mp hX).2.2 w
      (X.part_subset_support p hw)))
  obtain ⟨A_V0, hzAV0, hAV0⟩ :=
    mem_trimTypeSet.mp ((isClean_iff_of_mem_part hz).mp (allClean_iff.mp (isTrim_iff.mp hX).2.2 z
      (X.part_subset_support p hz)))
  let U0 : CompactOpens W := O_U ⊓ A_U0
  let V0 : CompactOpens W := O_V ⊓ A_V0
  have hwU0 : w ∈ (U0 : Set W) := ⟨hwOU, hwAU0⟩
  have hzV0 : z ∈ (V0 : Set W) := ⟨hzOV, hzAV0⟩
  have hU0_trim : X.IsTrimSet p U0 := hAU0.of_le_of_mem_part hw ⟨hwOU, hwAU0⟩ inf_le_right
  have hV0_trim : X.IsTrimSet p V0 := hAV0.of_le_of_mem_part hz ⟨hzOV, hzAV0⟩ inf_le_right
  have hstep : ∀ (x : W), x ∈ X.part p → ∀ (A : CompactOpens W),
      x ∈ (A : Set W) → X.IsTrimSet p A → ∀ (B : CompactOpens W),
      ∃ A' : CompactOpens W, A' ≤ A ∧ x ∈ (A' : Set W) ∧ X.IsTrimSet p A' ∧
        X.IsTrimSet p (A \ A') ∧ (A' ≤ B ∨ Disjoint (A' : Set W) (B : Set W)) := by
    intro x hxp A hxA hA B
    let A₀ : CompactOpens W := if x ∈ (B : Set W) then A ⊓ B else A \ B
    have hxA₀ : x ∈ (A₀ : Set W) := by by_cases hxB : x ∈ (B : Set W) <;> simp [A₀, hxB, hxA]
    have hA₀_le : A₀ ≤ A := by by_cases hxB : x ∈ (B : Set W) <;> simp [A₀, hxB]
    have hA₀_disj : A₀ ≤ B ∨ Disjoint (A₀ : Set W) (B : Set W) := by
      by_cases hxB : x ∈ (B : Set W)
      · left; simp [A₀, hxB]
      · right; simp only [A₀, hxB, ↓reduceIte, CompactOpens.coe_sdiff]
        exact disjoint_sdiff_self_left
    have hxd : x ∈ derivedSet (X.part p) := (X.part_subset_derivedSet_part_iff.mpr hp) hxp
    obtain ⟨x', ⟨hx'A₀, hx'p⟩, hx'ne⟩ :=
      (mem_derivedSet.trans accPt_iff_nhds).mp hxd A₀ (A₀.isOpen.mem_nhds hxA₀)
    obtain ⟨K, hxK, hKx'⟩ :=
      IsBooleanSpace.exists_compactOpens_subset isClosed_singleton.isOpen_compl (Ne.symm hx'ne)
    let A' := A₀ ⊓ K
    have hxA' : x ∈ (A' : Set W) := ⟨hxA₀, hxK⟩
    have hx'not : x' ∉ (A' : Set W) := fun h ↦ hKx' h.2 rfl
    refine ⟨A', inf_le_left.trans hA₀_le, hxA',
      hA.of_le_of_mem_part hxp hxA' (inf_le_left.trans hA₀_le),
      hA.sdiff_of_nonempty ⟨x', ⟨hA₀_le hx'A₀, hx'not⟩, hx'p⟩, ?_⟩
    exact hA₀_disj.imp (fun h ↦ inf_le_left.trans h) (fun h ↦ h.mono_left inf_le_left)
  let UNxt := fun (n : ℕ) (C : {A : CompactOpens W // w ∈ (A : Set W) ∧ X.IsTrimSet p A}) ↦
    hstep w hw C.1 C.2.1 C.2.2 (B_enum n)
  let U_seq_p : ℕ → {A : CompactOpens W // w ∈ (A : Set W) ∧ X.IsTrimSet p A} :=
    Nat.rec ⟨U0, hwU0, hU0_trim⟩ fun n C ↦
      ⟨Classical.choose (UNxt n C),
        (Classical.choose_spec (UNxt n C)).2.1,
        (Classical.choose_spec (UNxt n C)).2.2.1⟩
  let VNxt := fun (n : ℕ) (C : {A : CompactOpens W // z ∈ (A : Set W) ∧ X.IsTrimSet p A}) ↦
    hstep z hz C.1 C.2.1 C.2.2 (B_enum n)
  let V_seq_p : ℕ → {A : CompactOpens W // z ∈ (A : Set W) ∧ X.IsTrimSet p A} :=
    Nat.rec ⟨V0, hzV0, hV0_trim⟩ fun n C ↦
      ⟨Classical.choose (VNxt n C),
        (Classical.choose_spec (VNxt n C)).2.1,
        (Classical.choose_spec (VNxt n C)).2.2.1⟩
  let U : ℕ → CompactOpens W := fun n ↦ (U_seq_p n).1
  let V : ℕ → CompactOpens W := fun n ↦ (V_seq_p n).1
  have hU_anti : ∀ n, U (n + 1) ≤ U n := fun n ↦ (Classical.choose_spec (UNxt n (U_seq_p n))).1
  have hV_anti : ∀ n, V (n + 1) ≤ V n := fun n ↦ (Classical.choose_spec (VNxt n (V_seq_p n))).1
  have hwU : ∀ n, w ∈ (U n : Set W) := fun n ↦ (U_seq_p n).2.1
  have hzV : ∀ n, z ∈ (V n : Set W) := fun n ↦ (V_seq_p n).2.1
  have hU_inter : (⋂ n, (U n : Set W)) = {w} := iInter_eq_singleton_of_split_enum B_enum hsurj hwU
    fun n ↦ (Classical.choose_spec (UNxt n (U_seq_p n))).2.2.2.2
  have hV_inter : (⋂ n, (V n : Set W)) = {z} := iInter_eq_singleton_of_split_enum B_enum hsurj hzV
    fun n ↦ (Classical.choose_spec (VNxt n (V_seq_p n))).2.2.2.2
  let P_seq : ℕ → CompactOpens W := fun n ↦ U n \ U (n + 1)
  let Q_seq : ℕ → CompactOpens W := fun n ↦ V n \ V (n + 1)
  have hU_sub : ∀ {m n : ℕ}, m ≤ n → U n ≤ U m := antitone_compactOpens_le hU_anti
  have hV_sub : ∀ {m n : ℕ}, m ≤ n → V n ≤ V m := antitone_compactOpens_le hV_anti
  have hP_trim : ∀ m, X.IsTrimSet p (P_seq m) := fun m ↦
    (Classical.choose_spec (UNxt m (U_seq_p m))).2.2.2.1
  have hQ_trim : ∀ m, X.IsTrimSet p (Q_seq m) := fun m ↦
    (Classical.choose_spec (VNxt m (V_seq_p m))).2.2.2.1
  have hhom : ∀ m : ℕ, ∃ ψ : (P_seq m : Set W) ≃ₜ (Q_seq m : Set W),
      ∀ (x : (P_seq m : Set W)) (s : P), (ψ x : W) ∈ X.part s ↔ (x : W) ∈ X.part s := fun m ↦ by
    obtain ⟨ψ, _, hpart⟩ := hX.exists_homeomorph_of_isTrimSet hX (hP_trim m) (hQ_trim m)
    exact ⟨ψ, hpart⟩
  choose ψ hψ_part using hhom
  have hP_disj : Pairwise fun m n ↦ Disjoint (P_seq m) (P_seq n) :=
    fun _ _ h ↦ pairwise_disjoint_diff_chain hU_sub h
  have hQ_disj : Pairwise fun m n ↦ Disjoint (Q_seq m) (Q_seq n) :=
    fun _ _ h ↦ pairwise_disjoint_diff_chain hV_sub h
  have hnearU : ∀ k : ℕ, ∃ K : ℕ,
      ∀ x ∈ (U K : Set W), x ≠ w → ∃ m, x ∈ (P_seq m : Set W) ∧ Q_seq m ≤ V k := fun k ↦
    ⟨k, fun x hxK hxw ↦
      let ⟨m, hkm, hxm, hxmn⟩ :=
        exists_sdiff_of_iInter_eq_singleton hU_sub hU_inter (k := k) hxK hxw
      ⟨m, ⟨hxm, hxmn⟩, sdiff_le.trans (hV_sub hkm)⟩⟩
  have hnearV : ∀ k : ℕ, ∃ K : ℕ,
      ∀ x ∈ (V K : Set W), x ≠ z → ∃ m, x ∈ (Q_seq m : Set W) ∧ P_seq m ≤ U k := fun k ↦
    ⟨k, fun x hxK hxz ↦
      let ⟨m, hkm, hxm, hxmn⟩ :=
        exists_sdiff_of_iInter_eq_singleton hV_sub hV_inter (k := k) hxK hxz
      ⟨m, ⟨hxm, hxmn⟩, sdiff_le.trans (hU_sub hkm)⟩⟩
  have hfixed_open : IsOpen {x : W | x ≠ w ∧ x ≠ z ∧
      (∀ m, x ∉ (P_seq m : Set W)) ∧ (∀ m, x ∉ (Q_seq m : Set W))} := by
    have heq : {x : W | x ≠ w ∧ x ≠ z ∧
        (∀ m, x ∉ (P_seq m : Set W)) ∧ (∀ m, x ∉ (Q_seq m : Set W))} =
        ((U0 ⊔ V0 : CompactOpens W) : Set W)ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, CompactOpens.coe_sup, Set.mem_union]
      refine ⟨fun ⟨hxw, hxz, hnP, hnQ⟩ hxUV ↦ ?_, fun hxUV ↦ ?_⟩
      · rcases hxUV with hxU | hxV
        · obtain ⟨m, _, hxm, hxmn⟩ :=
            exists_sdiff_of_iInter_eq_singleton hU_sub hU_inter (k := 0) hxU hxw
          exact hnP m ⟨hxm, hxmn⟩
        · obtain ⟨m, _, hxm, hxmn⟩ :=
            exists_sdiff_of_iInter_eq_singleton hV_sub hV_inter (k := 0) hxV hxz
          exact hnQ m ⟨hxm, hxmn⟩
      · refine ⟨fun h ↦ hxUV (Or.inl (h ▸ hwU0)), fun h ↦ hxUV (Or.inr (h ▸ hzV0)),
          fun m hm ↦ hxUV (Or.inl ((sdiff_le.trans (hU_sub (Nat.zero_le m))) hm)),
          fun m hm ↦ hxUV (Or.inr ((sdiff_le.trans (hV_sub (Nat.zero_le m))) hm))⟩
    rw [heq]
    exact (U0 ⊔ V0).isCompact.isClosed.isOpen_compl
  have hres := homeomorph_of_nested_involution X w z hne U V P_seq Q_seq
    hU_anti hV_anti hwU hzV (hUV0.mono inf_le_left inf_le_left) hU_inter hV_inter
    (fun m ↦ sdiff_le.trans (hU_sub (Nat.zero_le m)))
    (fun m ↦ sdiff_le.trans (hV_sub (Nat.zero_le m)))
    (fun m h ↦ h.2 (hwU (m + 1))) (fun m h ↦ h.2 (hzV (m + 1)))
    hP_disj hQ_disj ψ hψ_part (fun s ↦ by
      have hws : w ∈ X.part s ↔ s = p := ⟨fun h ↦ X.eq_of_mem_part h hw, fun h ↦ h ▸ hw⟩
      have hzs : z ∈ X.part s ↔ s = p := ⟨fun h ↦ X.eq_of_mem_part h hz, fun h ↦ h ▸ hz⟩
      rw [hws, hzs])
    hnearU hnearV hfixed_open
  exact ⟨hres.1, hres.2⟩

private lemma exists_isPosetHomeomorph_apply_eq_nonprincipal
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) {w z : W} (hne : w ≠ z)
    (hJ : X.trimIdeal hX w = X.trimIdeal hX z)
    (hnonmax : ¬ ∃ m ∈ X.trimIdeal hX w, ∀ x ∈ X.trimIdeal hX w, Order.PosetOrder.le x m) :
    ∃ φ : W ≃ₜ W, X.IsPosetHomeomorph X φ ∧ φ w = z := by
  classical
  let J := X.trimIdeal hX w
  have hwJ : ∀ p : P, p ∈ J ↔ p ∈ X.trimTypeSet w := fun p ↦ mem_trimIdeal hX w
  have hsstrict_above : ∀ a ∈ J, ∃ b ∈ J, Order.PosetOrder.sstrict a b := by
    intro a haJ
    have hnot : ¬ ∀ x ∈ J, Order.PosetOrder.le x a := fun h ↦ hnonmax ⟨a, haJ, h⟩
    push Not at hnot
    obtain ⟨t, htJ, hnta⟩ := hnot
    obtain ⟨b, hbJ, hab, htb⟩ := J.directed haJ htJ
    exact ⟨b, hbJ, hab, fun hba ↦ hnta (hba ▸ htb)⟩
  have hshrink : ∀ (x : W) (_ : X.trimIdeal hX x = J) (a : P) (_ : a ∈ J)
      (O : CompactOpens W) (_ : x ∈ (O : Set W)),
      ∃ (c : P) (K : CompactOpens W),
        c ∈ J ∧ Order.PosetOrder.sstrict a c ∧ K ≤ O ∧ x ∈ (K : Set W) ∧ X.IsTrimSet c K := by
    intro x hxJ a haJ O hxO
    obtain ⟨b, hbJ, hab⟩ := hsstrict_above a haJ
    have hb_mem : b ∈ X.trimTypeSet x := by
      have : b ∈ X.trimIdeal hX x := hxJ.symm ▸ hbJ
      exact (mem_trimIdeal hX x).mp this
    obtain ⟨D, hxD, hD⟩ := mem_trimTypeSet.mp hb_mem
    obtain ⟨c, K, hxK, hKOD, hK⟩ := hasTrimBasis_iff.mp (isTrim_iff.mp hX).1
      x ((O ⊓ D : CompactOpens W) : Set W) (O ⊓ D).isOpen ⟨hxO, hxD⟩
    have hcJ : c ∈ J := by
      rw [← hxJ]; exact (mem_trimIdeal hX x).mpr (mem_trimTypeSet.mpr ⟨K, hxK, hK⟩)
    have hbc : Order.PosetOrder.le b c := by
      have hcD : c ∈ X.type (D : Set W) :=
        X.type_mono (hKOD.trans Set.inter_subset_right) (mem_type.mpr hK.nonempty_inter_part)
      rw [(isTrimSet_iff.mp hD).1, Order.PosetOrder.mem_upperClosure] at hcD
      obtain ⟨_, rfl, hle⟩ := hcD
      exact hle
    have hac : Order.PosetOrder.sstrict a c :=
      ⟨Order.PosetOrder.le_trans hab.1 hbc,
        fun hca ↦ hab.2 (Order.PosetOrder.le_antisymm hab.1 (hca ▸ hbc))⟩
    exact ⟨c, K, hcJ, hac, hKOD.trans Set.inter_subset_left, hxK, hK⟩
  have _ : Countable (CompactOpens W) := _root_.IsBooleanSpace.instCountableCompactOpens W
  obtain ⟨B_enum, hsurj⟩ := exists_surjective_nat (CompactOpens W)
  obtain ⟨O_U, O_V, hwOU, hzOV, hUV0⟩ := exists_disjoint_compactOpens_nhds hne
  obtain ⟨q0, U0, hwU0, hU0O, hU0tr⟩ :=
    hasTrimBasis_iff.mp (isTrim_iff.mp hX).1 w (O_U : Set W) O_U.isOpen hwOU
  have hq0J : q0 ∈ J := (hwJ q0).mpr (mem_trimTypeSet.mpr ⟨U0, hwU0, hU0tr⟩)
  obtain ⟨r0, V0, hr0J, hq0r0, hV0O, hzV0, hV0tr⟩ := hshrink z hJ.symm q0 hq0J O_V hzOV
  let State := {s : P × CompactOpens W × P × CompactOpens W //
    s.1 ∈ J ∧ s.2.2.1 ∈ J ∧ Order.PosetOrder.sstrict s.1 s.2.2.1 ∧
    s.2.1 ≤ O_U ∧ w ∈ (s.2.1 : Set W) ∧ X.IsTrimSet s.1 s.2.1 ∧
    s.2.2.2 ≤ O_V ∧ z ∈ (s.2.2.2 : Set W) ∧ X.IsTrimSet s.2.2.1 s.2.2.2}
  let s0 : State := ⟨(q0, U0, r0, V0), hq0J, hr0J, hq0r0, hU0O, hwU0, hU0tr, hV0O, hzV0, hV0tr⟩
  have hstep : ∀ (n : ℕ) (s : State),
      ∃ (s' : State) (E F : CompactOpens W),
        s'.1.2.1 ≤ s.1.2.1 ∧ s'.1.2.2.2 ≤ s.1.2.2.2 ∧
        (s'.1.2.1 ≤ B_enum n ∨ Disjoint (s'.1.2.1 : Set W) (B_enum n : Set W)) ∧
        (s'.1.2.2.2 ≤ B_enum n ∨ Disjoint (s'.1.2.2.2 : Set W) (B_enum n : Set W)) ∧
        Order.PosetOrder.sstrict s.1.2.2.1 s'.1.1 ∧
        E ≤ s.1.2.1 \ s'.1.2.1 ∧ X.IsTrimSet s.1.2.2.1 E ∧
        X.IsTrimSet s.1.1 ((s.1.2.1 \ s'.1.2.1) \ E) ∧
        F ≤ s.1.2.2.2 \ s'.1.2.2.2 ∧ X.IsTrimSet s'.1.1 F ∧
        X.IsTrimSet s.1.2.2.1 ((s.1.2.2.2 \ s'.1.2.2.2) \ F) := by
    intro n ⟨⟨qn, Un, rn, Vn⟩, hqnJ, hrnJ, hqrn, hUnO, hwUn, hUntr, hVnO, hzVn, hVntr⟩
    let OU : CompactOpens W := if w ∈ (B_enum n : Set W) then Un ⊓ B_enum n else Un \ B_enum n
    have hwOU' : w ∈ (OU : Set W) := by by_cases h : w ∈ (B_enum n : Set W) <;> simp [OU, h, hwUn]
    have hOU_le : OU ≤ Un := by by_cases h : w ∈ (B_enum n : Set W) <;> simp [OU, h]
    have hOU_split : OU ≤ B_enum n ∨ Disjoint (OU : Set W) (B_enum n : Set W) := by
      by_cases h : w ∈ (B_enum n : Set W)
      · left; simp [OU, h]
      · right; simp [OU, h, disjoint_sdiff_self_left]
    obtain ⟨qn1, Un1, hqn1J, hrqn1, hUn1OU, hwUn1, hUn1tr⟩ := hshrink w rfl rn hrnJ OU hwOU'
    let OV : CompactOpens W := if z ∈ (B_enum n : Set W) then Vn ⊓ B_enum n else Vn \ B_enum n
    have hzOV' : z ∈ (OV : Set W) := by by_cases h : z ∈ (B_enum n : Set W) <;> simp [OV, h, hzVn]
    have hOV_le : OV ≤ Vn := by by_cases h : z ∈ (B_enum n : Set W) <;> simp [OV, h]
    have hOV_split : OV ≤ B_enum n ∨ Disjoint (OV : Set W) (B_enum n : Set W) := by
      by_cases h : z ∈ (B_enum n : Set W)
      · left; simp [OV, h]
      · right; simp [OV, h, disjoint_sdiff_self_left]
    obtain ⟨rn1, Vn1, hrn1J, hqrn1, hVn1OV, hzVn1, hVn1tr⟩ :=
      hshrink z hJ.symm qn1 hqn1J OV hzOV'
    have hqn_not_Un1 : qn ∉ X.type (Un1 : Set W) := by
      rw [(isTrimSet_iff.mp hUn1tr).1, Order.PosetOrder.mem_upperClosure]
      rintro ⟨q, hq, hq1n⟩
      rw [Set.mem_singleton_iff] at hq
      rw [hq] at hq1n
      have hqn_lt : Order.PosetOrder.sstrict qn qn1 :=
        ⟨Order.PosetOrder.le_trans hqrn.1 hrqn1.1,
          fun h ↦ hqrn.2 (Order.PosetOrder.le_antisymm hqrn.1 (h ▸ hrqn1.1))⟩
      exact hqn_lt.2 (Order.PosetOrder.le_antisymm hqn_lt.1 hq1n)
    have hUn_diff : X.IsTrimSet qn (Un \ Un1) := hUntr.sdiff_of_notMem_type hqn_not_Un1
    obtain ⟨E, hEU, hEtr, hUrem⟩ :=
      hX.exists_trimSet_le_and_sdiff hUn_diff (hqrn.1.elim id fun h ↦ (hqrn.2 h).elim)
    have hrn_not_Vn1 : rn ∉ X.type (Vn1 : Set W) := by
      rw [(isTrimSet_iff.mp hVn1tr).1, Order.PosetOrder.mem_upperClosure]
      rintro ⟨r, hr, hr1n⟩
      rw [Set.mem_singleton_iff] at hr
      rw [hr] at hr1n
      have hrn_lt : Order.PosetOrder.sstrict rn rn1 :=
        ⟨Order.PosetOrder.le_trans hrqn1.1 hqrn1.1,
          fun h ↦ hrqn1.2 (Order.PosetOrder.le_antisymm hrqn1.1 (h ▸ hqrn1.1))⟩
      exact hrn_lt.2 (Order.PosetOrder.le_antisymm hrn_lt.1 hr1n)
    have hVn_diff : X.IsTrimSet rn (Vn \ Vn1) := hVntr.sdiff_of_notMem_type hrn_not_Vn1
    obtain ⟨F, hFV, hFtr, hVrem⟩ :=
      hX.exists_trimSet_le_and_sdiff hVn_diff (hrqn1.1.elim id fun h ↦ (hrqn1.2 h).elim)
    have hUn1_le : Un1 ≤ Un := hUn1OU.trans hOU_le
    have hVn1_le : Vn1 ≤ Vn := hVn1OV.trans hOV_le
    refine ⟨⟨(qn1, Un1, rn1, Vn1), hqn1J, hrn1J, hqrn1, hUn1_le.trans hUnO, hwUn1, hUn1tr,
      hVn1_le.trans hVnO, hzVn1, hVn1tr⟩, E, F, hUn1_le, hVn1_le,
      hOU_split.imp (fun h ↦ hUn1OU.trans h) (fun h ↦ h.mono_left hUn1OU),
      hOV_split.imp (fun h ↦ hVn1OV.trans h) (fun h ↦ h.mono_left hVn1OV),
      hrqn1, hEU, hEtr, hUrem, hFV, hFtr, hVrem⟩
  let seq : ℕ → State := Nat.rec s0 fun n cur ↦ Classical.choose (hstep n cur)
  let E : ℕ → CompactOpens W := fun n ↦ Classical.choose (Classical.choose_spec (hstep n (seq n)))
  let F : ℕ → CompactOpens W :=
    fun n ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep n (seq n))))
  have hspec : ∀ n,
      (seq (n + 1)).1.2.1 ≤ (seq n).1.2.1 ∧
      (seq (n + 1)).1.2.2.2 ≤ (seq n).1.2.2.2 ∧
      ((seq (n + 1)).1.2.1 ≤ B_enum n ∨
        Disjoint ((seq (n + 1)).1.2.1 : Set W) (B_enum n : Set W)) ∧
      ((seq (n + 1)).1.2.2.2 ≤ B_enum n ∨
        Disjoint ((seq (n + 1)).1.2.2.2 : Set W) (B_enum n : Set W)) ∧
      Order.PosetOrder.sstrict (seq n).1.2.2.1 (seq (n + 1)).1.1 ∧
      E n ≤ (seq n).1.2.1 \ (seq (n + 1)).1.2.1 ∧
      X.IsTrimSet (seq n).1.2.2.1 (E n) ∧
      X.IsTrimSet (seq n).1.1 (((seq n).1.2.1 \ (seq (n + 1)).1.2.1) \ E n) ∧
      F n ≤ (seq n).1.2.2.2 \ (seq (n + 1)).1.2.2.2 ∧
      X.IsTrimSet (seq (n + 1)).1.1 (F n) ∧
      X.IsTrimSet (seq n).1.2.2.1 (((seq n).1.2.2.2 \ (seq (n + 1)).1.2.2.2) \ F n) :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n (seq n))))
  let U : ℕ → CompactOpens W := fun n ↦ (seq n).1.2.1
  let V : ℕ → CompactOpens W := fun n ↦ (seq n).1.2.2.2
  have hU_anti : ∀ n, U (n + 1) ≤ U n := fun n ↦ (hspec n).1
  have hV_anti : ∀ n, V (n + 1) ≤ V n := fun n ↦ (hspec n).2.1
  have hwU : ∀ n, w ∈ (U n : Set W) := fun n ↦ (seq n).2.2.2.2.2.1
  have hzV : ∀ n, z ∈ (V n : Set W) := fun n ↦ (seq n).2.2.2.2.2.2.2.2.1
  have hU0_O : U 0 ≤ O_U := (seq 0).2.2.2.2.1
  have hV0_O : V 0 ≤ O_V := (seq 0).2.2.2.2.2.2.2.1
  have hU_inter : (⋂ n, (U n : Set W)) = {w} :=
    iInter_eq_singleton_of_split_enum B_enum hsurj hwU fun n ↦ (hspec n).2.2.1
  have hV_inter : (⋂ n, (V n : Set W)) = {z} :=
    iInter_eq_singleton_of_split_enum B_enum hsurj hzV fun n ↦ (hspec n).2.2.2.1
  have hU_sub : ∀ {m n : ℕ}, m ≤ n → U n ≤ U m := antitone_compactOpens_le hU_anti
  have hV_sub : ∀ {m n : ℕ}, m ≤ n → V n ≤ V m := antitone_compactOpens_le hV_anti
  let P_seq : ℕ → CompactOpens W := fun m ↦
    if m % 2 = 0 then E (m / 2)
    else (U (m / 2 + 1) \ U (m / 2 + 2)) \ E (m / 2 + 1)
  let Q_seq : ℕ → CompactOpens W := fun m ↦
    if m % 2 = 0 then (V (m / 2) \ V (m / 2 + 1)) \ F (m / 2)
    else F (m / 2)
  have hP_even : ∀ n, P_seq (2 * n) = E n := fun n ↦ by simp [P_seq]
  have hP_odd : ∀ n, P_seq (2 * n + 1) = (U (n + 1) \ U (n + 2)) \ E (n + 1) := fun n ↦ by
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [P_seq, hmod, hdiv]
  have hQ_even : ∀ n, Q_seq (2 * n) = (V n \ V (n + 1)) \ F n := fun n ↦ by simp [Q_seq]
  have hQ_odd : ∀ n, Q_seq (2 * n + 1) = F n := fun n ↦ by
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [Q_seq, hmod, hdiv]
  have hP_slice : ∀ m, P_seq m ≤ U (m / 2 + m % 2) \ U (m / 2 + m % 2 + 1) := by
    intro m; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : (2 * k) / 2 + (2 * k) % 2 = k := by omega
      rw [hk, hP_even]; exact (hspec k).2.2.2.2.2.1
    · have hk : (2 * k + 1) / 2 + (2 * k + 1) % 2 = k + 1 := by omega
      rw [hk, hP_odd]; exact sdiff_le
  have hQ_slice : ∀ m, Q_seq m ≤ V (m / 2) \ V (m / 2 + 1) := by
    intro m; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : (2 * k) / 2 = k := by omega
      rw [hk, hQ_even]; exact sdiff_le
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk, hQ_odd]; exact (hspec k).2.2.2.2.2.2.2.2.1
  have hP_disj : Pairwise fun m₁ m₂ ↦ Disjoint (P_seq m₁) (P_seq m₂) := by
    intro m₁ m₂ hne
    by_cases hidx : m₁ / 2 + m₁ % 2 = m₂ / 2 + m₂ % 2
    · rcases Nat.even_or_odd' m₁ with ⟨k₁, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' m₂ with ⟨k₂, rfl | rfl⟩
      · exact (hne (by omega)).elim
      · have hk : k₁ = k₂ + 1 := by omega
        subst hk; rw [hP_even, hP_odd]; exact disjoint_sdiff_self_right
      · have hk : k₂ = k₁ + 1 := by omega
        subst hk; rw [hP_odd, hP_even]; exact disjoint_sdiff_self_left
      · exact (hne (by omega)).elim
    · exact (pairwise_disjoint_diff_chain hU_sub hidx).mono (hP_slice m₁) (hP_slice m₂)
  have hQ_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Q_seq m₁) (Q_seq m₂) := by
    intro m₁ m₂ hne
    by_cases hidx : m₁ / 2 = m₂ / 2
    · rcases Nat.even_or_odd' m₁ with ⟨k₁, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' m₂ with ⟨k₂, rfl | rfl⟩
      · exact (hne (by omega)).elim
      · have hk : k₁ = k₂ := by omega
        subst hk; rw [hQ_even, hQ_odd]; exact disjoint_sdiff_self_left
      · have hk : k₁ = k₂ := by omega
        subst hk; rw [hQ_odd, hQ_even]; exact disjoint_sdiff_self_right
      · exact (hne (by omega)).elim
    · exact (pairwise_disjoint_diff_chain hV_sub hidx).mono (hQ_slice m₁) (hQ_slice m₂)
  have hhom : ∀ m : ℕ, ∃ ψ : (P_seq m : Set W) ≃ₜ (Q_seq m : Set W),
      ∀ (x : (P_seq m : Set W)) (s : P), (ψ x : W) ∈ X.part s ↔ (x : W) ∈ X.part s := by
    intro m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [hP_even, hQ_even]
      obtain ⟨ψ, _, hpart⟩ := hX.exists_homeomorph_of_isTrimSet hX
        (hspec k).2.2.2.2.2.2.1 (hspec k).2.2.2.2.2.2.2.2.2.2
      exact ⟨ψ, hpart⟩
    · rw [hP_odd, hQ_odd]
      obtain ⟨ψ, _, hpart⟩ := hX.exists_homeomorph_of_isTrimSet hX
        (hspec (k + 1)).2.2.2.2.2.2.2.1 (hspec k).2.2.2.2.2.2.2.2.2.1
      exact ⟨ψ, hpart⟩
  choose ψ hψ_part using hhom
  have hnearU : ∀ k : ℕ, ∃ K : ℕ,
      ∀ x ∈ (U K : Set W), x ≠ w → ∃ m, x ∈ (P_seq m : Set W) ∧ Q_seq m ≤ V k := by
    intro k
    refine ⟨k + 1, fun x hxK hxw ↦ ?_⟩
    obtain ⟨j, hkj, hxj, hxjn⟩ :=
      exists_sdiff_of_iInter_eq_singleton hU_sub hU_inter (k := k + 1) hxK hxw
    by_cases hxE : x ∈ (E j : Set W)
    · refine ⟨2 * j, ?_, ?_⟩
      · rw [hP_even]; exact hxE
      · rw [hQ_even]; exact sdiff_le.trans (sdiff_le.trans (hV_sub (Nat.le_of_succ_le hkj)))
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      refine ⟨2 * m + 1, ?_, ?_⟩
      · rw [hP_odd]; rw [hm_eq] at hxj hxjn hxE; exact ⟨⟨hxj, hxjn⟩, hxE⟩
      · rw [hQ_odd]
        exact (hspec m).2.2.2.2.2.2.2.2.1.trans (sdiff_le.trans (hV_sub (by omega : k ≤ m)))
  have hnearV : ∀ k : ℕ, ∃ K : ℕ,
      ∀ x ∈ (V K : Set W), x ≠ z → ∃ m, x ∈ (Q_seq m : Set W) ∧ P_seq m ≤ U k := by
    intro k
    refine ⟨k, fun x hxK hxz ↦ ?_⟩
    obtain ⟨j, hkj, hxj, hxjn⟩ :=
      exists_sdiff_of_iInter_eq_singleton hV_sub hV_inter (k := k) hxK hxz
    by_cases hxF : x ∈ (F j : Set W)
    · refine ⟨2 * j + 1, ?_, ?_⟩
      · rw [hQ_odd]; exact hxF
      · rw [hP_odd]
        exact sdiff_le.trans (sdiff_le.trans (hU_sub (Nat.le_trans hkj (Nat.le_succ j))))
    · refine ⟨2 * j, ?_, ?_⟩
      · rw [hQ_even]; exact ⟨⟨hxj, hxjn⟩, hxF⟩
      · rw [hP_even]
        exact (hspec j).2.2.2.2.2.1.trans (sdiff_le.trans (hU_sub hkj))
  have hfixed_open : IsOpen {x : W | x ≠ w ∧ x ≠ z ∧
      (∀ m, x ∉ (P_seq m : Set W)) ∧ (∀ m, x ∉ (Q_seq m : Set W))} := by
    let R₀ : CompactOpens W := (U 0 \ U 1) \ E 0
    have heq : {x : W | x ≠ w ∧ x ≠ z ∧
        (∀ m, x ∉ (P_seq m : Set W)) ∧ (∀ m, x ∉ (Q_seq m : Set W))} =
        ((U 0 ⊔ V 0 : CompactOpens W) : Set W)ᶜ ∪ (R₀ : Set W) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, CompactOpens.coe_sup]
      refine ⟨fun ⟨hxw, hxz, hnP, hnQ⟩ ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hxUV : x ∈ (U 0 : Set W) ∪ (V 0 : Set W)
        · right
          rcases hxUV with hxU | hxV
          · obtain ⟨j, _, hxj, hxjn⟩ :=
              exists_sdiff_of_iInter_eq_singleton hU_sub hU_inter (k := 0) hxU hxw
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · exact ⟨⟨hxj, hxjn⟩, fun hE0 ↦
                hnP 0 (by rw [show (0 : ℕ) = 2 * 0 from rfl, hP_even]; exact hE0)⟩
            · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
              by_cases hxE : x ∈ (E j : Set W)
              · exact (hnP (2 * j) (by rw [hP_even]; exact hxE)).elim
              · rw [hm_eq, Nat.succ_eq_add_one] at hxj hxjn hxE
                exact (hnP (2 * m + 1) (by rw [hP_odd]; exact ⟨⟨hxj, hxjn⟩, hxE⟩)).elim
          · obtain ⟨j, _, hxj, hxjn⟩ :=
              exists_sdiff_of_iInter_eq_singleton hV_sub hV_inter (k := 0) hxV hxz
            by_cases hxF : x ∈ (F j : Set W)
            · exact (hnQ (2 * j + 1) (by rw [hQ_odd]; exact hxF)).elim
            · exact (hnQ (2 * j) (by rw [hQ_even]; exact ⟨⟨hxj, hxjn⟩, hxF⟩)).elim
        · exact Or.inl hxUV
      · rcases hx with hcompl | hR
        · refine ⟨fun h ↦ hcompl (Or.inl (h ▸ hwU 0)), fun h ↦ hcompl (Or.inr (h ▸ hzV 0)),
            fun m hm ↦ hcompl (Or.inl ((sdiff_le.trans (hU_sub (Nat.zero_le _))) (hP_slice m hm))),
            fun m hm ↦ hcompl (Or.inr ((sdiff_le.trans (hV_sub (Nat.zero_le _))) (hQ_slice m hm)))⟩
        · refine ⟨fun h ↦ hR.1.2 (h ▸ hwU 1), fun h ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
          · have h1 : z ∈ (U 0 : Set W) := h ▸ hR.1.1
            have h2 : z ∈ (V 0 : Set W) := hzV 0
            exact Set.disjoint_left.mp (compactOpens_disjoint_coe (hUV0.mono hU0_O hV0_O)) h1 h2
          · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
            · rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · rw [hP_even] at hm; exact hR.2 hm
              · rw [hP_even] at hm
                exact hR.1.2 ((hU_sub hkpos) ((hspec k).2.2.2.2.2.1 hm).1)
            · have hm1 : x ∈ (U (k + 1) : Set W) := ((hP_odd k ▸ hm).1).1
              exact hR.1.2 (hU_sub (Nat.succ_le_succ (Nat.zero_le k)) hm1)
          · have h1 : x ∈ (U 0 : Set W) := hR.1.1
            have h2 : x ∈ (V 0 : Set W) := (sdiff_le.trans (hV_sub (Nat.zero_le _))) (hQ_slice m hm)
            exact Set.disjoint_left.mp (compactOpens_disjoint_coe (hUV0.mono hU0_O hV0_O)) h1 h2
    rw [heq]
    exact ((U 0 ⊔ V 0).isCompact.isClosed.isOpen_compl).union R₀.isOpen
  have hwz_part : ∀ s : P, w ∈ X.part s ↔ z ∈ X.part s := by
    intro s
    have hwnot : w ∉ X.part s := fun hws ↦ hnonmax ⟨s,
      (hX.trimIdeal_eq_principal_iff.mpr hws) ▸
        Order.PosetOrder.Ideal.mem_principal.mpr (Order.PosetOrder.le_refl s),
      fun t ht ↦ by
        change t ∈ X.trimIdeal hX w at ht
        rw [hX.trimIdeal_eq_principal_iff.mpr hws, Order.PosetOrder.Ideal.mem_principal] at ht
        exact ht⟩
    have hznot : z ∉ X.part s := fun hzs ↦ hnonmax ⟨s,
      hJ ▸ (hX.trimIdeal_eq_principal_iff.mpr hzs) ▸
        Order.PosetOrder.Ideal.mem_principal.mpr (Order.PosetOrder.le_refl s),
      fun t ht ↦ by
        change t ∈ X.trimIdeal hX w at ht
        rw [hJ, hX.trimIdeal_eq_principal_iff.mpr hzs, Order.PosetOrder.Ideal.mem_principal] at ht
        exact ht⟩
    exact ⟨fun h ↦ (hwnot h).elim, fun h ↦ (hznot h).elim⟩
  have hres := homeomorph_of_nested_involution X w z hne U V P_seq Q_seq
    hU_anti hV_anti hwU hzV (hUV0.mono hU0_O hV0_O)
    hU_inter hV_inter
    (fun m ↦ (hP_slice m).trans (sdiff_le.trans (hU_sub (Nat.zero_le _))))
    (fun m ↦ (hQ_slice m).trans (sdiff_le.trans (hV_sub (Nat.zero_le _))))
    (fun m hm ↦ (hP_slice m hm).2 (hwU (m / 2 + m % 2 + 1)))
    (fun m hm ↦ (hQ_slice m hm).2 (hzV (m / 2 + 1)))
    hP_disj hQ_disj ψ hψ_part hwz_part hnearU hnearV hfixed_open
  exact ⟨hres.1, hres.2⟩

/-- Orbit transitivity on trim-type ideal fibers: if two points `w, z` of a second-countable
Boolean space equipped with a trim `P`-partition `X` share the same `trimIdeal`, then there is a
`P`-automorphism `φ : W ≃ₜ W` mapping `w` to `z`. -/
theorem IsTrim.exists_isPosetHomeomorph_apply_eq
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) {w z : W}
    (hJ : X.trimIdeal hX w = X.trimIdeal hX z) :
    ∃ φ : W ≃ₜ W, X.IsPosetHomeomorph X φ ∧ φ w = z := by
  by_cases heq : w = z
  · subst heq; exact ⟨Homeomorph.refl W, IsPosetHomeomorph.refl X, rfl⟩
  · by_cases hmax : ∃ p ∈ X.trimIdeal hX w, ∀ q ∈ X.trimIdeal hX w, Order.PosetOrder.le q p
    · obtain ⟨p, hpJ, hpmax⟩ := hmax
      have hprinc : X.trimIdeal hX w = Order.PosetOrder.Ideal.principal p := by
        ext q
        rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe,
          Order.PosetOrder.Ideal.mem_principal]
        exact ⟨hpmax q, fun hqp ↦ (X.trimIdeal hX w).lower hqp hpJ⟩
      have hw : w ∈ X.part p := hX.trimIdeal_eq_principal_iff.mp hprinc
      have hz : z ∈ X.part p := hX.trimIdeal_eq_principal_iff.mp (hJ ▸ hprinc)
      by_cases hpirr : p ∈ Order.PosetOrder.irreflexiveSet P
      · obtain ⟨O_U, O_V, hwO, hzO, hdisj⟩ := exists_disjoint_compactOpens_nhds heq
        obtain ⟨A₀, hwA₀, hA₀⟩ :=
          mem_trimTypeSet.mp ((isClean_iff_of_mem_part hw).mp
            (allClean_iff.mp (isTrim_iff.mp hX).2.2 w (X.part_subset_support p hw)))
        obtain ⟨B₀, hzB₀, hB₀⟩ :=
          mem_trimTypeSet.mp ((isClean_iff_of_mem_part hz).mp
            (allClean_iff.mp (isTrim_iff.mp hX).2.2 z (X.part_subset_support p hz)))
        let A := O_U ⊓ A₀
        let B := O_V ⊓ B₀
        have hA : X.IsTrimSet p A := hA₀.of_le_of_mem_part hw ⟨hwO, hwA₀⟩ inf_le_right
        have hB : X.IsTrimSet p B := hB₀.of_le_of_mem_part hz ⟨hzO, hzB₀⟩ inf_le_right
        obtain ⟨ψ, _, hψ⟩ := hX.exists_homeomorph_of_isTrimSet hX hA hB
        have hdisjAB : Disjoint A B := hdisj.mono inf_le_left inf_le_left
        refine ⟨homeomorph_of_swap_clopens A B hdisjAB ψ,
          homeomorph_of_swap_clopens_isPosetHomeomorph X A B hdisjAB ψ hψ, ?_⟩
        have hwA : w ∈ (A : Set W) := ⟨hwO, hwA₀⟩
        have hzB : z ∈ (B : Set W) := ⟨hzO, hzB₀⟩
        have hφw_in : (ψ ⟨w, hwA⟩).1 ∈ (B : Set W) ∩ X.part p :=
          ⟨(ψ ⟨w, hwA⟩).2, (hψ ⟨w, hwA⟩ p).mpr hw⟩
        have hφw_eq : (ψ ⟨w, hwA⟩).1 = z := (isTrimSet_iff.mp hB).2 hpirr hφw_in ⟨hzB, hz⟩
        rw [homeomorph_of_swap_clopens_apply_left A B hdisjAB ψ hwA, hφw_eq]
      · exact exists_isPosetHomeomorph_apply_eq_refl hX (not_not.mp hpirr) heq hw hz
    · exact exists_isPosetHomeomorph_apply_eq_nonprincipal hX heq hJ hmax

/-- Orbit characterization by trim-type ideals: the fibers of `X.trimIdeal hX` coincide with
the orbits of `P`-automorphisms of `(W, X)`. -/
theorem IsTrim.trimIdeal_eq_iff_exists_isPosetHomeomorph
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) (w z : W) :
    X.trimIdeal hX w = X.trimIdeal hX z ↔
      ∃ φ : W ≃ₜ W, X.IsPosetHomeomorph X φ ∧ φ w = z := by
  refine ⟨hX.exists_isPosetHomeomorph_apply_eq, ?_⟩
  rintro ⟨φ, hφ, rfl⟩
  exact (hφ.trimIdeal_eq hX hX w).symm

end OrbitTransitivity

end TopologicalSpace.PosetPartition
