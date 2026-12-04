module

public import PaperLib.Combinatorics.MatroidHodge.BergmanKahler
public import PaperLib.Combinatorics.MatroidHodge.FanResolve

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conormal Subdivision Fans, Divisor Classes, Truncation Cap-Product, and Rank-1 Base Cases

Develops the tropical conormal fan machinery built on `SubdivSeq` of
`(bergmanFan M₁).prod (bergmanFan M₂)`:

1. Coordinate functions `baseX`/`baseY`/`baseZ` and their subdivision pushforwards
   `subdivX`/`subdivY`/`subdivZ`/`subdivZReal`, linear-form membership, and resolution
   existence `exists_resolvesOn`.
2. Conormal nef divisor classes `conormalDelta` and `conormalGamma`, `fullKahler_conormal`,
   and `isLorentzianNefPair_conormal`.
3. Truncation cap-product reduction (`truncProdSubfan`, `exists_trunc_conormal_eq`, and
   `balancedDeg_conormalDelta_pow_mul_gamma_eq_zero_of_rank_le`).
4. Rank-`1` base cases `balancedDeg_conormalGamma_pow_of_rank_one_left` and
   `balancedDeg_conormalGamma_pow_of_rank_one_right`.

## Main declarations
- `Matroid.baseX`, `Matroid.baseY`, `Matroid.baseZ`, `Matroid.subdivX`, `Matroid.subdivY`,
  `Matroid.subdivZ`, `Matroid.subdivZReal`, `Matroid.ResolvesOn`, `Matroid.exists_resolvesOn`.
- `Matroid.conormalDelta`, `Matroid.conormalGamma`, `Matroid.fullKahler_conormal`,
  `Matroid.isLorentzianNefPair_conormal`.
- `Matroid.exists_trunc_conormal_eq`,
  `Matroid.balancedDeg_conormalDelta_pow_mul_gamma_eq_zero_of_rank_le`.
- `Matroid.balancedDeg_conormalGamma_pow_of_rank_one_left`,
  `Matroid.balancedDeg_conormalGamma_pow_of_rank_one_right`.
-/

@[expose] public section

open BigOperators Finset

namespace Matroid

variable {α : Type} [Finite α] [DecidableEq α]

/-! ### 1. Conormal Coordinates and Hyperplane Resolution -/

section Coordinates

/-- Left Bergman indicator coordinate on rays of `(bergmanFan M₁) × (bergmanFan M₂)`. -/
def baseX (M₁ M₂ : Matroid α) (v : BergmanRay M₁ ⊕ BergmanRay M₂) (i : α) : ℕ :=
  match v with
  | Sum.inl F => if i ∈ F.val then 1 else 0
  | Sum.inr _ => 0

/-- Right Bergman indicator coordinate on rays of `(bergmanFan M₁) × (bergmanFan M₂)`. -/
def baseY (M₁ M₂ : Matroid α) (v : BergmanRay M₁ ⊕ BergmanRay M₂) (i : α) : ℕ :=
  match v with
  | Sum.inl _ => 0
  | Sum.inr G => if i ∈ G.val then 1 else 0

/-- Combined conormal indicator coordinate `baseX + baseY`. -/
def baseZ (M₁ M₂ : Matroid α) (v : BergmanRay M₁ ⊕ BergmanRay M₂) (i : α) : ℕ :=
  baseX M₁ M₂ v i + baseY M₁ M₂ v i

omit [Finite α] in
@[simp] lemma baseX_inl (M₁ M₂ : Matroid α) (F : BergmanRay M₁) (i : α) :
    baseX M₁ M₂ (Sum.inl F) i = if i ∈ F.val then 1 else 0 := rfl

omit [Finite α] in
@[simp] lemma baseX_inr (M₁ M₂ : Matroid α) (G : BergmanRay M₂) (i : α) :
    baseX M₁ M₂ (Sum.inr G) i = 0 := rfl

omit [Finite α] in
@[simp] lemma baseY_inl (M₁ M₂ : Matroid α) (F : BergmanRay M₁) (i : α) :
    baseY M₁ M₂ (Sum.inl F) i = 0 := rfl

omit [Finite α] in
@[simp] lemma baseY_inr (M₁ M₂ : Matroid α) (G : BergmanRay M₂) (i : α) :
    baseY M₁ M₂ (Sum.inr G) i = if i ∈ G.val then 1 else 0 := rfl

omit [Finite α] in
@[simp] lemma baseZ_eq_add (M₁ M₂ : Matroid α) (v : BergmanRay M₁ ⊕ BergmanRay M₂) (i : α) :
    baseZ M₁ M₂ v i = baseX M₁ M₂ v i + baseY M₁ M₂ v i := rfl

/-- Left Bergman ray coordinate pushed forward along a subdivision sequence `seq`. -/
noncomputable def subdivX {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (w : V) (i : α) : ℕ :=
  ∑ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ * baseX M₁ M₂ v₀ i

/-- Right Bergman ray coordinate pushed forward along a subdivision sequence `seq`. -/
noncomputable def subdivY {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (w : V) (i : α) : ℕ :=
  ∑ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ * baseY M₁ M₂ v₀ i

/-- Combined conormal ray coordinate `subdivX + subdivY`. -/
noncomputable def subdivZ {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (w : V) (i : α) : ℕ :=
  ∑ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂, seq.rayCoeff w v₀ * baseZ M₁ M₂ v₀ i

/-- Real-valued conormal coordinate restricted to a ground subset `E : Finset α`. -/
noncomputable def subdivZReal {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (E : Finset α) (w : V) (i : E) : ℝ :=
  (subdivZ seq w i.1 : ℝ)

@[simp] lemma subdivZ_eq_add {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (w : V) (i : α) :
    subdivZ seq w i = subdivX seq w i + subdivY seq w i := by
  simp only [subdivZ, subdivX, subdivY, baseZ_eq_add, mul_add, Finset.sum_add_distrib]

@[simp] lemma subdivZReal_apply {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (E : Finset α) (w : V) (i : E) :
    subdivZReal seq E w i = (subdivZ seq w i.1 : ℝ) := rfl

lemma subdivX_eq_sum_left {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (w : V) (i : α) :
    subdivX seq w i =
      ∑ F : BergmanRay M₁, seq.rayCoeff w (Sum.inl F) * (if i ∈ F.val then 1 else 0) := by
  simp only [subdivX, Fintype.sum_sum_type, baseX_inl, baseX_inr, mul_zero,
    Finset.sum_const_zero, add_zero]

lemma subdivY_eq_sum_right {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (w : V) (i : α) :
    subdivY seq w i =
      ∑ G : BergmanRay M₂, seq.rayCoeff w (Sum.inr G) * (if i ∈ G.val then 1 else 0) := by
  simp only [subdivY, Fintype.sum_sum_type, baseY_inl, baseY_inr, mul_zero,
    Finset.sum_const_zero, zero_add]

lemma baseX_diff_mem_linForms {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {i j : α} (hi : i ∈ M₁.E) (hj : j ∈ M₁.E) :
    (fun v : BergmanRay M₁ ⊕ BergmanRay M₂ ↦
        (baseX M₁ M₂ v i : ℝ) - (baseX M₁ M₂ v j : ℝ)) ∈
      ((bergmanFan M₁).prod (bergmanFan M₂)).linForms := by
  rw [SimplicialFan.mem_prod_linForms_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_bergmanFan_linForms_iff]
    let c : α → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    refine ⟨c, by simp [c, mem_groundFinset.mpr hi, mem_groundFinset.mpr hj], fun F ↦ ?_⟩
    simp only [Function.comp_apply, baseX_inl, c, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    split_ifs <;> simp
  · have h0 : ((fun v : BergmanRay M₁ ⊕ BergmanRay M₂ ↦
        (baseX M₁ M₂ v i : ℝ) - (baseX M₁ M₂ v j : ℝ)) ∘ Sum.inr) = 0 := by
      ext G; simp
    rw [h0]; exact (bergmanFan M₂).linForms.zero_mem

lemma baseY_diff_mem_linForms {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {i j : α} (hi : i ∈ M₂.E) (hj : j ∈ M₂.E) :
    (fun v : BergmanRay M₁ ⊕ BergmanRay M₂ ↦
        (baseY M₁ M₂ v i : ℝ) - (baseY M₁ M₂ v j : ℝ)) ∈
      ((bergmanFan M₁).prod (bergmanFan M₂)).linForms := by
  rw [SimplicialFan.mem_prod_linForms_iff]
  refine ⟨?_, ?_⟩
  · have h0 : ((fun v : BergmanRay M₁ ⊕ BergmanRay M₂ ↦
        (baseY M₁ M₂ v i : ℝ) - (baseY M₁ M₂ v j : ℝ)) ∘ Sum.inl) = 0 := by
      ext F; simp
    rw [h0]; exact (bergmanFan M₁).linForms.zero_mem
  · rw [mem_bergmanFan_linForms_iff]
    let c : α → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    refine ⟨c, by simp [c, mem_groundFinset.mpr hi, mem_groundFinset.mpr hj], fun G ↦ ?_⟩
    simp only [Function.comp_apply, baseY_inr, c, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    split_ifs <;> simp

lemma subdivZ_diff_mem_linForms {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    {i j : α} (hi₁ : i ∈ M₁.E) (hj₁ : j ∈ M₁.E) (hi₂ : i ∈ M₂.E) (hj₂ : j ∈ M₂.E) :
    (fun w : V ↦ (subdivZ seq w i : ℝ) - (subdivZ seq w j : ℝ)) ∈ S.linForms := by
  have hbase : (fun v : BergmanRay M₁ ⊕ BergmanRay M₂ ↦
        (baseZ M₁ M₂ v i : ℝ) - (baseZ M₁ M₂ v j : ℝ)) ∈
      ((bergmanFan M₁).prod (bergmanFan M₂)).linForms := by
    have hEq : (fun v : BergmanRay M₁ ⊕ BergmanRay M₂ ↦
          (baseZ M₁ M₂ v i : ℝ) - (baseZ M₁ M₂ v j : ℝ)) =
        (fun v ↦ (baseX M₁ M₂ v i : ℝ) - (baseX M₁ M₂ v j : ℝ)) +
        (fun v ↦ (baseY M₁ M₂ v i : ℝ) - (baseY M₁ M₂ v j : ℝ)) := by
      ext v; simp only [Pi.add_apply, baseZ_eq_add, Nat.cast_add]; ring
    rw [hEq]
    exact ((bergmanFan M₁).prod (bergmanFan M₂)).linForms.add_mem
      (baseX_diff_mem_linForms hi₁ hj₁) (baseY_diff_mem_linForms hi₂ hj₂)
  have hpush := seq.linForms_push hbase
  have hEq : (fun w : V ↦ ∑ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂,
        (seq.rayCoeff w v₀ : ℝ) * ((baseZ M₁ M₂ v₀ i : ℝ) - (baseZ M₁ M₂ v₀ j : ℝ))) =
      fun w ↦ (subdivZ seq w i : ℝ) - (subdivZ seq w j : ℝ) := by
    ext w
    simp only [subdivZ, Nat.cast_sum, Nat.cast_mul, mul_sub, Finset.sum_sub_distrib]
  rwa [hEq] at hpush

lemma subdivZReal_diff_mem_linForms {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E) (i j : E) :
    (fun w : V ↦ subdivZReal seq E w i - subdivZReal seq E w j) ∈ S.linForms :=
  subdivZ_diff_mem_linForms seq (hE₁ i.2) (hE₁ j.2) (hE₂ i.2) (hE₂ j.2)

/-- Resolution predicate: all pairwise differences of `subdivZ` on `E` have compatible signs on
every 2-cone of `S`. -/
def ResolvesOn {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (E : Finset α) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, S.IsResolvedBy fun w ↦ (subdivZ seq w i : ℤ) - (subdivZ seq w j : ℤ)

lemma ResolvesOn.compat {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S}
    {E : Finset α} (hres : ResolvesOn seq E) :
    ∀ u w : V, ({u, w} : Finset V) ∈ S.cones →
      ∀ i j : E,
        0 ≤ (subdivZReal seq E u i - subdivZReal seq E u j) *
            (subdivZReal seq E w i - subdivZReal seq E w j) := by
  intro u w huw i j
  have hz : (0 : ℤ) ≤
      ((subdivZ seq u i.1 : ℤ) - (subdivZ seq u j.1 : ℤ)) *
      ((subdivZ seq w i.1 : ℤ) - (subdivZ seq w j.1 : ℤ)) :=
    hres i.1 i.2 j.1 j.2 u w huw
  have hzR : (0 : ℝ) ≤
      ((((subdivZ seq u i.1 : ℤ) - (subdivZ seq u j.1 : ℤ)) *
      ((subdivZ seq w i.1 : ℤ) - (subdivZ seq w j.1 : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast hz
  simpa only [subdivZReal_apply, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hzR

/-- Existence of a 2-cone subdivision sequence resolving `subdivZ` on any finite set `E`. -/
theorem exists_resolvesOn (M₁ M₂ : Matroid α) [M₁.Loopless] [M₂.Loopless] (E : Finset α) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (S : SimplicialFan V)
      (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S),
      ResolvesOn seq E := by
  let Ls : List ((BergmanRay M₁ ⊕ BergmanRay M₂) → ℤ) :=
    (E ×ˢ E).toList.map fun p v₀ ↦ (baseZ M₁ M₂ v₀ p.1 : ℤ) - (baseZ M₁ M₂ v₀ p.2 : ℤ)
  obtain ⟨V, _, _, S, seq, hres⟩ :=
    SimplicialFan.exists_resolve_list ((bergmanFan M₁).prod (bergmanFan M₂)) Ls
  refine ⟨V, ‹_›, ‹_›, S, seq, fun i hi j hj ↦ ?_⟩
  have hmem : (fun v₀ ↦ (baseZ M₁ M₂ v₀ i : ℤ) - (baseZ M₁ M₂ v₀ j : ℤ)) ∈ Ls := by
    refine List.mem_map.mpr ⟨(i, j), ?_, rfl⟩
    exact Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hi, hj⟩)
  have hr := hres _ hmem
  have hEq : SimplicialFan.pushIntForm seq
      (fun v₀ ↦ (baseZ M₁ M₂ v₀ i : ℤ) - (baseZ M₁ M₂ v₀ j : ℤ)) =
      fun w ↦ (subdivZ seq w i : ℤ) - (subdivZ seq w j : ℤ) := by
    ext w
    simp only [SimplicialFan.pushIntForm_apply, subdivZ, Nat.cast_sum, Nat.cast_mul, mul_sub,
      Finset.sum_sub_distrib]
  rwa [hEq] at hr

end Coordinates

/-! ### 2. Conormal Divisor Classes, Nefness, and Lorentzian Kähler Package -/

section ConormalClasses

private lemma isNef_zero {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V) :
    S.IsNef 0 :=
  fun _ _ ↦ ⟨0, by simp, fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩

/-- Balancedness of any conormal subdivision fan `S`. -/
lemma isBalanced_conormal {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S) :
    S.IsBalanced :=
  seq.isBalanced ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂))

/-- Every conormal subdivision fan `S` satisfies the full Kähler package. -/
theorem fullKahler_conormal {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S) :
    S.FullKahler (isBalanced_conormal seq) :=
  seq.fullKahler ((fullKahler_bergmanFan M₁).prod (fullKahler_bergmanFan M₂))

/-- First conormal divisor class `δ = seq^*(α_{M₁} ⊗ 1)`. -/
noncomputable def conormalDelta {M₁ M₂ : Matroid α} [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S) :
    S.piece 1 :=
  seq.pullOne (SimplicialFan.prodClass (bergmanAlpha M₁) 0)

/-- Second conormal divisor class `γ = gammaClass S (subdivZReal seq E) e₀`. -/
noncomputable def conormalGamma {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (E : Finset α) (e₀ : E) : S.piece 1 :=
  let _ : Nonempty E := ⟨e₀⟩
  SimplicialFan.gammaClass S (subdivZReal seq E) e₀

lemma conormalGamma_val {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    (E : Finset α) (e₀ : E) :
    let _ : Nonempty E := ⟨e₀⟩
    (conormalGamma seq E e₀).1 =
      ∑ w : V, (subdivZReal seq E w e₀ -
        Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)) • S.rayClass w :=
  rfl

lemma conormalGamma_eq_of_mem {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E) (e₁ e₂ : E) :
    conormalGamma seq E e₁ = conormalGamma seq E e₂ := by
  let _ : Nonempty E := ⟨e₁⟩
  exact SimplicialFan.gammaClass_eq_of_linForms S (subdivZReal seq E)
    (subdivZReal_diff_mem_linForms seq hE₁ hE₂) e₁ e₂

lemma isNef_conormalDelta {M₁ M₂ : Matroid α} [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S) :
    S.IsNef (conormalDelta seq) :=
  seq.isNef_pullOne ((isNef_bergmanAlpha M₁).prod (isNef_zero (bergmanFan M₂)))

lemma isNef_conormalGamma {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hres : ResolvesOn seq E) (e₀ : E) :
    S.IsNef (conormalGamma seq E e₀) := by
  let _ : Nonempty E := ⟨e₀⟩
  exact SimplicialFan.isNef_gammaClass S (subdivZReal seq E)
    (subdivZReal_diff_mem_linForms seq hE₁ hE₂) hres.compat e₀

/-- `(conormalDelta seq, conormalGamma seq E e₀)` is a Lorentzian nef pair on `S`. -/
theorem isLorentzianNefPair_conormal {M₁ M₂ : Matroid α} [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E) (hE₂ : (E : Set α) ⊆ M₂.E)
    (hres : ResolvesOn seq E) (e₀ : E) :
    GradedAlgebra.IsLorentzianNefPair S.piece S.dim
      (S.balancedDeg (isBalanced_conormal seq))
      (conormalDelta seq).2 (conormalGamma seq E e₀).2 :=
  (fullKahler_conormal seq).isLorentzianNefPair (isNef_conormalDelta seq)
    (isNef_conormalGamma seq hE₁ hE₂ hres e₀)

end ConormalClasses

/-! ### 3. Truncation Subfan Embedding and Cap-Product Reduction -/

section TruncationReduction

omit [DecidableEq α] in
/-- Ray embedding `BergmanRay (M₁.truncateTo (M₁.rank - 1)) ↪ BergmanRay M₁`. -/
noncomputable def truncRayEmb (M₁ : Matroid α) [M₁.Loopless] [M₁.Nonempty] (hr : 2 ≤ M₁.rank) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    BergmanRay (M₁.truncateTo (M₁.rank - 1)) ↪ BergmanRay M₁ :=
  { toFun := fun G ↦
      have hG : M₁.IsFlat (G.val : Set α) ∧ M₁.rk (G.val : Set α) < M₁.rank - 1 := by
        rcases (truncateTo_isFlat_iff M₁ (M₁.rank - 1)).mp G.isFlat with hEq | hpair
        · exact absurd hEq G.ssubset_ground.ne
        · exact hpair
      ⟨G.val, hG.1, G.nonempty, by simpa [truncateTo_E] using G.ssubset_ground⟩
    inj' := fun _ _ h ↦ BergmanRay.ext (congrArg (BergmanRay.val (M := M₁)) h) }

omit [DecidableEq α] in
@[simp] lemma truncRayEmb_val (M₁ : Matroid α) [M₁.Loopless] [M₁.Nonempty] (hr : 2 ≤ M₁.rank)
    (G : BergmanRay (M₁.truncateTo (M₁.rank - 1))) :
    (truncRayEmb M₁ hr G).val = G.val := rfl

omit [DecidableEq α] in
lemma truncRayEmb_rk_lt (M₁ : Matroid α) [M₁.Loopless] [M₁.Nonempty] (hr : 2 ≤ M₁.rank)
    (G : BergmanRay (M₁.truncateTo (M₁.rank - 1))) :
    M₁.rk ((truncRayEmb M₁ hr G).val : Set α) < M₁.rank - 1 := by
  rcases (truncateTo_isFlat_iff M₁ (M₁.rank - 1)).mp G.isFlat with hEq | hpair
  · exact absurd hEq G.ssubset_ground.ne
  · exact hpair.2

lemma truncPull_bergmanAlpha (M₁ : Matroid α) [M₁.Loopless] [M₁.Nonempty] (hr : 2 ≤ M₁.rank) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    truncPull M₁ hr (bergmanAlpha M₁).1 = (bergmanAlpha (M₁.truncateTo (M₁.rank - 1))).1 := by
  dsimp only
  let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
  let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
  let T := M₁.truncateTo (M₁.rank - 1)
  obtain ⟨e, he⟩ := M₁.ground_nonempty
  rw [bergmanAlpha_eq_at M₁ he, bergmanAlpha_eq_at T (by simpa [T, truncateTo_E] using he),
    bergmanAlphaAt_val, bergmanAlphaAt_val, map_sum]
  let S_lt := Finset.univ.filter fun F : BergmanRay M₁ ↦ M₁.rk (F.val : Set α) < M₁.rank - 1
  have h1 : (∑ F : BergmanRay M₁,
      truncPull M₁ hr ((if e ∈ F.val then (1 : ℝ) else 0) • (bergmanFan M₁).rayClass F)) =
      ∑ F ∈ S_lt,
        (if e ∈ F.val then (1 : ℝ) else 0) • truncPull M₁ hr ((bergmanFan M₁).rayClass F) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_lt)]
    · exact Finset.sum_congr rfl fun F _ ↦ map_smul _ _ _
    · intro F _ hF
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hF
      rw [map_smul, truncPull_rayClass_of_not_lt M₁ hr F hF, smul_zero]
  rw [h1]
  refine Finset.sum_bij
    (fun F hF ↦ ⟨F.val,
      (truncateTo_isFlat_iff M₁ _).mpr (Or.inr ⟨F.isFlat, (Finset.mem_filter.mp hF).2⟩),
      F.nonempty, by simpa [T, truncateTo_E] using F.ssubset_ground⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ BergmanRay.ext (congrArg (BergmanRay.val (M := T)) h))
    (fun G _ ↦ by
      have hG : M₁.IsFlat (G.val : Set α) ∧ M₁.rk (G.val : Set α) < M₁.rank - 1 := by
        rcases (truncateTo_isFlat_iff M₁ (M₁.rank - 1)).mp G.isFlat with hEq | hpair
        · exact absurd hEq G.ssubset_ground.ne
        · exact hpair
      let F : BergmanRay M₁ := ⟨G.val, hG.1, G.nonempty,
        by simpa [T, truncateTo_E] using G.ssubset_ground⟩
      exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hG.2⟩, BergmanRay.ext rfl⟩)
    (fun F hF ↦ by
      rw [truncPull_rayClass_of_lt M₁ hr F (Finset.mem_filter.mp hF).2])

/-- Codimension-`1` induced subfan embedding
`(bergmanFan (M₁.truncateTo (M₁.rank - 1))) × (bergmanFan M₂) ↪ (bergmanFan M₁) × (bergmanFan M₂)`.
-/
noncomputable def truncProdSubfan (M₁ M₂ : Matroid α) [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
    (hr : 2 ≤ M₁.rank) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    SimplicialFan.SubfanEmbedding
      ((bergmanFan (M₁.truncateTo (M₁.rank - 1))).prod (bergmanFan M₂))
      ((bergmanFan M₁).prod (bergmanFan M₂)) :=
  let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
  let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
  let T := M₁.truncateTo (M₁.rank - 1)
  let emb : BergmanRay T ⊕ BergmanRay M₂ ↪ BergmanRay M₁ ⊕ BergmanRay M₂ :=
    ⟨Sum.map (truncRayEmb M₁ hr) id,
      Sum.map_injective.mpr ⟨(truncRayEmb M₁ hr).injective, Function.injective_id⟩⟩
  { emb := emb
    dim_add_one := by
      simp only [SimplicialFan.prod_dim, bergmanFan_dim, truncateTo_rank]
      omega
    cones_iff := fun τ ↦ by
      rw [SimplicialFan.mem_prod_cones_iff, SimplicialFan.mem_prod_cones_iff]
      have hL : SimplicialFan.leftPart (τ.map emb) =
          (SimplicialFan.leftPart τ).map (truncRayEmb M₁ hr) := by
        ext F
        simp only [SimplicialFan.mem_leftPart, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨G | H, hmem, hEq⟩
          · exact ⟨G, hmem, Sum.inl.inj hEq⟩
          · cases hEq
        · rintro ⟨G, hG, rfl⟩
          exact ⟨Sum.inl G, hG, rfl⟩
      have hR : SimplicialFan.rightPart (τ.map emb) = SimplicialFan.rightPart τ := by
        ext H
        simp only [SimplicialFan.mem_rightPart, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨G | H', hmem, hEq⟩
          · cases hEq
          · exact (Sum.inr.inj hEq) ▸ hmem
        · intro hH
          exact ⟨Sum.inr H, hH, rfl⟩
      rw [hL, hR, mem_bergmanFan_cones_iff T, mem_bergmanFan_cones_iff M₁]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro hch A hA B hB
        obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        exact hch A' hA' B' hB'
      · intro hch A hA B hB
        exact hch (truncRayEmb M₁ hr A) (Finset.mem_map.mpr ⟨A, hA, rfl⟩)
          (truncRayEmb M₁ hr B) (Finset.mem_map.mpr ⟨B, hB, rfl⟩)
    linForms_comp := fun f hf ↦ by
      rw [SimplicialFan.mem_prod_linForms_iff] at hf ⊢
      refine ⟨?_, hf.2⟩
      obtain ⟨c, hc_sum, hfc⟩ := (mem_bergmanFan_linForms_iff M₁).mp hf.1
      have hgE : groundFinset T = groundFinset M₁ := by
        ext x; simp only [mem_groundFinset, T, truncateTo_E]
      rw [mem_bergmanFan_linForms_iff]
      refine ⟨c, by rw [hgE]; exact hc_sum, fun G ↦ ?_⟩
      exact hfc (truncRayEmb M₁ hr G) }

private lemma truncProdSubfan_restr_prodInl (M₁ M₂ : Matroid α) [M₁.Loopless] [M₁.Nonempty]
    [M₂.Loopless] (hr : 2 ≤ M₁.rank) (a : (bergmanFan M₁).ChowRing) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    (truncProdSubfan M₁ M₂ hr).restr
        (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂) a) =
      SimplicialFan.prodInlHom (bergmanFan (M₁.truncateTo (M₁.rank - 1))) (bergmanFan M₂)
        (truncPull M₁ hr a) := by
  dsimp only
  let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
  let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
  let T := M₁.truncateTo (M₁.rank - 1)
  have hhom : (truncProdSubfan M₁ M₂ hr).restr.comp
      (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂)) =
      (SimplicialFan.prodInlHom (bergmanFan T) (bergmanFan M₂)).comp (truncPull M₁ hr) := by
    refine (bergmanFan M₁).chowRing_algHom_ext fun F ↦ ?_
    simp only [AlgHom.comp_apply, SimplicialFan.prodInlHom_rayClass]
    by_cases hlt : M₁.rk (F.val : Set α) < M₁.rank - 1
    · let FT : BergmanRay T :=
        ⟨F.val, (truncateTo_isFlat_iff M₁ _).mpr (Or.inr ⟨F.isFlat, hlt⟩),
          F.nonempty, by simpa [T, truncateTo_E] using F.ssubset_ground⟩
      have hEmb : (truncProdSubfan M₁ M₂ hr).emb (Sum.inl FT) = Sum.inl F := by
        apply congrArg Sum.inl; exact BergmanRay.ext rfl
      rw [← hEmb, (truncProdSubfan M₁ M₂ hr).restr_rayClass_emb,
        truncPull_rayClass_of_lt M₁ hr F hlt, SimplicialFan.prodInlHom_rayClass]
    · rw [truncPull_rayClass_of_not_lt M₁ hr F hlt, map_zero]
      refine (truncProdSubfan M₁ M₂ hr).restr_rayClass_of_not_mem fun u hu ↦ ?_
      rcases u with G | H
      · have hFG : truncRayEmb M₁ hr G = F := Sum.inl.inj hu
        exact hlt (hFG ▸ truncRayEmb_rk_lt M₁ hr G)
      · cases hu
  exact AlgHom.congr_fun hhom a

private lemma truncProdSubfan_restr_prodInr (M₁ M₂ : Matroid α) [M₁.Loopless] [M₁.Nonempty]
    [M₂.Loopless] (hr : 2 ≤ M₁.rank) (b : (bergmanFan M₂).ChowRing) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    (truncProdSubfan M₁ M₂ hr).restr
        (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂) b) =
      SimplicialFan.prodInrHom (bergmanFan (M₁.truncateTo (M₁.rank - 1))) (bergmanFan M₂) b := by
  dsimp only
  let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
  let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
  have hhom : (truncProdSubfan M₁ M₂ hr).restr.comp
      (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂)) =
      SimplicialFan.prodInrHom (bergmanFan (M₁.truncateTo (M₁.rank - 1))) (bergmanFan M₂) := by
    refine (bergmanFan M₂).chowRing_algHom_ext fun G ↦ ?_
    simp only [AlgHom.comp_apply, SimplicialFan.prodInrHom_rayClass]
    have hEmb : (truncProdSubfan M₁ M₂ hr).emb (Sum.inr G) = Sum.inr G := rfl
    rw [← hEmb, (truncProdSubfan M₁ M₂ hr).restr_rayClass_emb]
  exact AlgHom.congr_fun hhom b

/-- Base cap-product identity on `(bergmanFan M₁) × (bergmanFan M₂)`. -/
theorem balancedDeg_prodInl_bergmanAlpha_mul_eq_trunc (M₁ M₂ : Matroid α)
    [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless] (hr : 2 ≤ M₁.rank)
    (x : ((bergmanFan M₁).prod (bergmanFan M₂)).piece
      (((bergmanFan M₁).prod (bergmanFan M₂)).dim - 1)) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    let S := (bergmanFan M₁).prod (bergmanFan M₂)
    let T := (bergmanFan (M₁.truncateTo (M₁.rank - 1))).prod (bergmanFan M₂)
    let sub := truncProdSubfan M₁ M₂ hr
    S.balancedDeg ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂))
        ⟨(SimplicialFan.prodClass (bergmanAlpha M₁) 0).1 * x.1, by
          have h1 := SetLike.GradedMul.mul_mem
            (SimplicialFan.prodClass (bergmanAlpha M₁) (0 : (bergmanFan M₂).piece 1)).2 x.2
          have hsub : T.dim + 1 = S.dim := sub.dim_add_one
          have hpos : 1 ≤ S.dim := by omega
          rwa [Nat.add_sub_of_le hpos] at h1⟩ =
      T.balancedDeg ((isBalanced_bergmanFan _).prod (isBalanced_bergmanFan M₂))
        ⟨sub.restr x.1, Eq.mp (congrArg (fun n ↦ sub.restr x.1 ∈ T.piece n)
          (by change S.dim - 1 = T.dim; have hsub : T.dim + 1 = S.dim := sub.dim_add_one; omega))
          (sub.restr_mem_piece x.2)⟩ := by
  dsimp only
  let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
  let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
  let S := (bergmanFan M₁).prod (bergmanFan M₂)
  let M₁T := M₁.truncateTo (M₁.rank - 1)
  let T := (bergmanFan M₁T).prod (bergmanFan M₂)
  let sub := truncProdSubfan M₁ M₂ hr
  have hsub_dim : T.dim + 1 = S.dim := sub.dim_add_one
  have hS_pos : 1 ≤ S.dim := by omega
  have hT_dim : T.dim = S.dim - 1 := by omega
  let hbalS := (isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂)
  let hbalT := (isBalanced_bergmanFan M₁T).prod (isBalanced_bergmanFan M₂)
  let φ₁ : S.piece (S.dim - 1) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ S.balancedDeg hbalS
        ⟨(SimplicialFan.prodClass (bergmanAlpha M₁) 0).1 * y.1, by
          have h1 := SetLike.GradedMul.mul_mem
            (SimplicialFan.prodClass (bergmanAlpha M₁) (0 : (bergmanFan M₂).piece 1)).2 y.2
          rwa [Nat.add_sub_of_le hS_pos] at h1⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul]; congr 1; apply Subtype.ext
        change _ * (r • y.1) = r • (_ * y.1); rw [mul_smul_comm] }
  let φ₂ : S.piece (S.dim - 1) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ T.balancedDeg hbalT
        ⟨sub.restr y.1, Eq.mp (congrArg (fun n ↦ sub.restr y.1 ∈ T.piece n) hT_dim.symm)
          (sub.restr_mem_piece y.2)⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; exact map_add sub.restr y₁.1 y₂.1
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul]; congr 1; apply Subtype.ext; exact map_smul sub.restr r y.1 }
  suffices hEq : φ₁ x = φ₂ x from hEq
  have hspan := S.piece_eq_span_coneMonomial (S.dim - 1)
  have hmem : x.1 ∈ Submodule.span ℝ {z | ∃ τ ∈ S.cones,
      τ.card = S.dim - 1 ∧ z = S.coneMonomial τ} := by rw [← hspan]; exact x.2
  refine Submodule.span_induction
    (p := fun y (hy : y ∈ Submodule.span ℝ _) ↦
      φ₁ ⟨y, hspan.symm ▸ hy⟩ = φ₂ ⟨y, hspan.symm ▸ hy⟩)
    (fun y hy ↦ ?_)
    (by change φ₁ 0 = φ₂ 0; rw [map_zero, map_zero])
    (fun a b ha hb iha ihb ↦ by
      have ha' : a ∈ S.piece (S.dim - 1) := hspan.symm ▸ ha
      have hb' : b ∈ S.piece (S.dim - 1) := hspan.symm ▸ hb
      change φ₁ (⟨a, ha'⟩ + ⟨b, hb'⟩) = φ₂ (⟨a, ha'⟩ + ⟨b, hb'⟩)
      rw [map_add, map_add, iha, ihb])
    (fun r a ha iha ↦ by
      have ha' : a ∈ S.piece (S.dim - 1) := hspan.symm ▸ ha
      change φ₁ (r • ⟨a, ha'⟩) = φ₂ (r • ⟨a, ha'⟩)
      rw [map_smul, map_smul, iha])
    hmem
  obtain ⟨τ, hτ, hcard, rfl⟩ := hy
  let σ₁ := SimplicialFan.leftPart τ
  let σ₂ := SimplicialFan.rightPart τ
  have hτ_prod := (SimplicialFan.mem_prod_cones_iff (bergmanFan M₁) (bergmanFan M₂)).mp hτ
  have hσ₁_le : σ₁.card ≤ (bergmanFan M₁).dim := (bergmanFan M₁).card_le_dim hτ_prod.1
  have hσ₂_le : σ₂.card ≤ (bergmanFan M₂).dim := (bergmanFan M₂).card_le_dim hτ_prod.2
  have hτ_eq : τ = σ₁.map SimplicialFan.inlEmb ∪ σ₂.map SimplicialFan.inrEmb := by
    ext z
    simp only [Finset.mem_union, Finset.mem_map, σ₁, σ₂, SimplicialFan.mem_leftPart,
      SimplicialFan.mem_rightPart]
    rcases z with F | G
    · simp only [SimplicialFan.inlEmb_apply, SimplicialFan.inrEmb_apply]
      refine ⟨fun h ↦ Or.inl ⟨F, h, rfl⟩, ?_⟩
      rintro (⟨F', h, hEq⟩ | ⟨_, _, hEq⟩)
      · exact Sum.inl.inj hEq ▸ h
      · cases hEq
    · simp only [SimplicialFan.inlEmb_apply, SimplicialFan.inrEmb_apply]
      refine ⟨fun h ↦ Or.inr ⟨G, h, rfl⟩, ?_⟩
      rintro (⟨_, _, hEq⟩ | ⟨G', h, hEq⟩)
      · cases hEq
      · exact Sum.inr.inj hEq ▸ h
  have hcard_sum : σ₁.card + σ₂.card = S.dim - 1 := by
    rw [← hcard, hτ_eq, Finset.card_union_of_disjoint (SimplicialFan.disjoint_map_inl_inr σ₁ σ₂),
      Finset.card_map, Finset.card_map]
  have hmon : S.coneMonomial τ =
      SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂)
        ((bergmanFan M₁).coneMonomial σ₁) *
      SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂)
        ((bergmanFan M₂).coneMonomial σ₂) := by
    rw [hτ_eq, SimplicialFan.coneMonomial_union _ (SimplicialFan.disjoint_map_inl_inr σ₁ σ₂),
      SimplicialFan.prodInlHom_coneMonomial, SimplicialFan.prodInrHom_coneMonomial]
  have hD : (SimplicialFan.prodClass (bergmanAlpha M₁) (0 : (bergmanFan M₂).piece 1)).1 =
      SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂) (bergmanAlpha M₁).1 := by
    change SimplicialFan.prodInlHom _ _ (bergmanAlpha M₁).1 +
      SimplicialFan.prodInrHom _ _ 0 = _
    rw [map_zero, add_zero]
  have hSdim : S.dim = (bergmanFan M₁).dim + (bergmanFan M₂).dim := rfl
  have hd₁_pos : 1 ≤ (bergmanFan M₁).dim := by rw [bergmanFan_dim]; omega
  by_cases hσ₁_eq : σ₁.card = (bergmanFan M₁).dim
  · -- Case A: `σ₁` has full dimension `d₁`, so both sides vanish in degree `> dim`.
    have hL0 : (SimplicialFan.prodClass (bergmanAlpha M₁) (0 : (bergmanFan M₂).piece 1)).1 *
        S.coneMonomial τ = 0 := by
      rw [hD, hmon, ← mul_assoc, ← map_mul]
      have hmem_gt : (bergmanAlpha M₁).1 * (bergmanFan M₁).coneMonomial σ₁ ∈
          (bergmanFan M₁).piece ((bergmanFan M₁).dim + 1) := by
        have h := SetLike.GradedMul.mul_mem (bergmanAlpha M₁).2
          (hσ₁_eq ▸ (bergmanFan M₁).coneMonomial_mem_piece σ₁)
        rwa [add_comm] at h
      rw [(bergmanFan M₁).piece_eq_bot_of_gt (Nat.lt_succ_self _), Submodule.mem_bot] at hmem_gt
      rw [hmem_gt, map_zero, zero_mul]
    have hR0 : sub.restr (S.coneMonomial τ) = 0 := by
      rw [hmon, map_mul, truncProdSubfan_restr_prodInl, truncProdSubfan_restr_prodInr]
      have hmem_gt : truncPull M₁ hr ((bergmanFan M₁).coneMonomial σ₁) ∈
          (bergmanFan M₁T).piece (bergmanFan M₁).dim :=
        truncPull_mem_piece M₁ hr (hσ₁_eq ▸ (bergmanFan M₁).coneMonomial_mem_piece σ₁)
      have hgt : (bergmanFan M₁T).dim < (bergmanFan M₁).dim := by
        rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank]; omega
      rw [(bergmanFan M₁T).piece_eq_bot_of_gt hgt, Submodule.mem_bot] at hmem_gt
      rw [hmem_gt, map_zero, zero_mul]
    have hL : φ₁ ⟨S.coneMonomial τ,
        hspan.symm ▸ Submodule.subset_span ⟨τ, hτ, hcard, rfl⟩⟩ = 0 := by
      change S.balancedDeg hbalS _ = 0
      rw [show (⟨_, _⟩ : S.piece S.dim) = 0 from Subtype.ext hL0, map_zero]
    have hR : φ₂ ⟨S.coneMonomial τ,
        hspan.symm ▸ Submodule.subset_span ⟨τ, hτ, hcard, rfl⟩⟩ = 0 := by
      change T.balancedDeg hbalT _ = 0
      rw [show (⟨_, _⟩ : T.piece T.dim) = 0 from Subtype.ext hR0, map_zero]
    rw [hL, hR]
  · -- Case B: `σ₁.card = d₁ - 1` and `σ₂.card = d₂`.
    have hσ₁_pred : σ₁.card = (bergmanFan M₁).dim - 1 := by omega
    have hσ₂_full : σ₂.card = (bergmanFan M₂).dim := by omega
    let x₁ : (bergmanFan M₁).piece ((bergmanFan M₁).dim - 1) :=
      ⟨(bergmanFan M₁).coneMonomial σ₁, hσ₁_pred ▸ (bergmanFan M₁).coneMonomial_mem_piece σ₁⟩
    let x₂ : (bergmanFan M₂).piece (bergmanFan M₂).dim :=
      ⟨(bergmanFan M₂).coneMonomial σ₂, hσ₂_full ▸ (bergmanFan M₂).coneMonomial_mem_piece σ₂⟩
    let ax₁ : (bergmanFan M₁).piece (bergmanFan M₁).dim :=
      ⟨(bergmanAlpha M₁).1 * x₁.1, by
        have h := SetLike.GradedMul.mul_mem (bergmanAlpha M₁).2 x₁.2
        rwa [Nat.add_sub_of_le hd₁_pos] at h⟩
    let tx₁ : (bergmanFan M₁T).piece (bergmanFan M₁T).dim :=
      ⟨truncPull M₁ hr x₁.1,
        Eq.mp (congrArg (fun n ↦ truncPull M₁ hr x₁.1 ∈ (bergmanFan M₁T).piece n)
          (by rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank]; omega))
          (truncPull_mem_piece M₁ hr x₁.2)⟩
    have hLHS : φ₁ ⟨S.coneMonomial τ, hspan.symm ▸ Submodule.subset_span ⟨τ, hτ, hcard, rfl⟩⟩ =
        (bergmanFan M₁).balancedDeg (isBalanced_bergmanFan M₁) ax₁ *
        (bergmanFan M₂).balancedDeg (isBalanced_bergmanFan M₂) x₂ := by
      change S.balancedDeg hbalS _ = _
      rw [← SimplicialFan.balancedDeg_prod_mul (isBalanced_bergmanFan M₁) (isBalanced_bergmanFan M₂)
        ax₁ x₂]
      congr 1; apply Subtype.ext
      change (SimplicialFan.prodClass (bergmanAlpha M₁) (0 : (bergmanFan M₂).piece 1)).1 *
          S.coneMonomial τ =
        SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂) ax₁.1 *
        SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂) x₂.1
      rw [hD, hmon, ← mul_assoc, ← map_mul]
    have hRHS : φ₂ ⟨S.coneMonomial τ, hspan.symm ▸ Submodule.subset_span ⟨τ, hτ, hcard, rfl⟩⟩ =
        (bergmanFan M₁T).balancedDeg (isBalanced_bergmanFan M₁T) tx₁ *
        (bergmanFan M₂).balancedDeg (isBalanced_bergmanFan M₂) x₂ := by
      change T.balancedDeg hbalT _ = _
      rw [← SimplicialFan.balancedDeg_prod_mul
        (isBalanced_bergmanFan M₁T) (isBalanced_bergmanFan M₂) tx₁ x₂]
      congr 1; apply Subtype.ext
      change sub.restr (S.coneMonomial τ) =
        SimplicialFan.prodInlHom (bergmanFan M₁T) (bergmanFan M₂) tx₁.1 *
        SimplicialFan.prodInrHom (bergmanFan M₁T) (bergmanFan M₂) x₂.1
      rw [hmon, map_mul, truncProdSubfan_restr_prodInl, truncProdSubfan_restr_prodInr]
    rw [hLHS, hRHS, balancedDeg_bergmanAlpha_mul_eq_trunc M₁ hr x₁]

private lemma subfan_restr_comp_pull {V_T V_S V_T' V_S' : Type}
    [Fintype V_T] [DecidableEq V_T] [Fintype V_S] [DecidableEq V_S]
    [Fintype V_T'] [DecidableEq V_T'] [Fintype V_S'] [DecidableEq V_S']
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    {T' : SimplicialFan V_T'} {S' : SimplicialFan V_S'}
    (sub : SimplicialFan.SubfanEmbedding T S) (sub' : SimplicialFan.SubfanEmbedding T' S')
    (seq : SimplicialFan.SubdivSeq S S') (seqT : SimplicialFan.SubdivSeq T T')
    (hrc1 : ∀ (u : V_T') (v₀ : V_T), seqT.rayCoeff u v₀ = seq.rayCoeff (sub'.emb u) (sub.emb v₀))
    (hrc2 : ∀ (u : V_T') (w₀ : V_S), (∀ v₀ : V_T, sub.emb v₀ ≠ w₀) →
      seq.rayCoeff (sub'.emb u) w₀ = 0)
    (x : S.ChowRing) :
    sub'.restr (seq.pull x) = seqT.pull (sub.restr x) := by
  have hhom : sub'.restr.comp seq.pull = seqT.pull.comp sub.restr := by
    refine S.chowRing_algHom_ext fun w₀ ↦ ?_
    simp only [AlgHom.comp_apply, seq.pull_rayClass, map_sum]
    have hL : (∑ w : V_S', sub'.restr ((seq.rayCoeff w w₀ : ℝ) • S'.rayClass w)) =
        ∑ u : V_T', (seq.rayCoeff (sub'.emb u) w₀ : ℝ) • T'.rayClass u := by
      have hsub : (∑ w : V_S', sub'.restr ((seq.rayCoeff w w₀ : ℝ) • S'.rayClass w)) =
          ∑ w ∈ Finset.univ.map sub'.emb,
            sub'.restr ((seq.rayCoeff w w₀ : ℝ) • S'.rayClass w) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
        have hnot : ∀ u : V_T', sub'.emb u ≠ w := fun u hu ↦
          hw (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, hu⟩)
        rw [map_smul, sub'.restr_rayClass_of_not_mem hnot, smul_zero]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, sub'.restr_rayClass_emb]
    rw [hL]
    by_cases hmem : ∃ v₀ : V_T, sub.emb v₀ = w₀
    · obtain ⟨v₀, rfl⟩ := hmem
      rw [sub.restr_rayClass_emb, seqT.pull_rayClass]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hrc1 u v₀]
    · have hnot : ∀ v₀ : V_T, sub.emb v₀ ≠ w₀ := fun v₀ hv₀ ↦ hmem ⟨v₀, hv₀⟩
      rw [sub.restr_rayClass_of_not_mem hnot, map_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [hrc2 u w₀ hnot, Nat.cast_zero, zero_smul]
  exact AlgHom.congr_fun hhom x

/-- Single-step truncation cap-product reduction for `deg_S(δ^{a+1} · γ^b)`. -/
lemma exists_trunc_conormal_step {M₁ M₂ : Matroid α} [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
    (hr : 2 ≤ M₁.rank) {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
    {E : Finset α} (hres : ResolvesOn seq E) (e₀ : E) {a b : ℕ} (hab : a + 1 + b = S.dim) :
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (S' : SimplicialFan V')
      (seq' : SimplicialFan.SubdivSeq
        ((bergmanFan (M₁.truncateTo (M₁.rank - 1))).prod (bergmanFan M₂)) S'),
      ResolvesOn seq' E ∧
      S.balancedDeg (isBalanced_conormal seq)
        ⟨(conormalDelta seq).1 ^ (a + 1) * (conormalGamma seq E e₀).1 ^ b,
          hab ▸ SetLike.GradedMul.mul_mem
            (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalDelta seq).2 (a + 1))
            (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 b)⟩ =
      S'.balancedDeg (isBalanced_conormal seq')
        ⟨(conormalDelta seq').1 ^ a * (conormalGamma seq' E e₀).1 ^ b, by
          have hab' : a + b = S'.dim := by
            rw [seq'.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim, truncateTo_rank]
            have hS := seq.dim_eq
            rw [SimplicialFan.prod_dim, bergmanFan_dim] at hS
            omega
          exact hab' ▸ SetLike.GradedMul.mul_mem
            (GradedAlgebra.pow_mem_of_mem_one S'.piece (conormalDelta seq').2 a)
            (GradedAlgebra.pow_mem_of_mem_one S'.piece (conormalGamma seq' E e₀).2 b)⟩ := by
  dsimp only
  let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
  let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
  let M₁T := M₁.truncateTo (M₁.rank - 1)
  let sub := truncProdSubfan M₁ M₂ hr
  obtain ⟨V', _, _, S', seq', sub', hrc1, hrc2, hcap'⟩ :=
    SimplicialFan.SubfanEmbedding.subdivCap
      ((isBalanced_bergmanFan M₁T).prod (isBalanced_bergmanFan M₂))
      ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂))
      sub (SimplicialFan.prodClass (bergmanAlpha M₁) 0)
      (balancedDeg_prodInl_bergmanAlpha_mul_eq_trunc M₁ M₂ hr) seq
  have hZ_eq : ∀ (u : V') (i : α), subdivZ seq' u i = subdivZ seq (sub'.emb u) i := by
    intro u i
    simp only [subdivZ]
    have hsub : (∑ v₀ : BergmanRay M₁ ⊕ BergmanRay M₂,
          seq.rayCoeff (sub'.emb u) v₀ * baseZ M₁ M₂ v₀ i) =
        ∑ v₀ ∈ Finset.univ.map sub.emb,
          seq.rayCoeff (sub'.emb u) v₀ * baseZ M₁ M₂ v₀ i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v₀ _ hv₀ ↦ ?_
      have hnot : ∀ vT, sub.emb vT ≠ v₀ := fun vT hvT ↦
        hv₀ (Finset.mem_map.mpr ⟨vT, Finset.mem_univ vT, hvT⟩)
      rw [hrc2 u v₀ hnot, zero_mul]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun vT _ ↦ ?_
    rw [hrc1 u vT]
    rcases vT with F | G <;> rfl
  have hres' : ResolvesOn seq' E := by
    intro i hi j hj u₁ u₂ hu₁₂
    have hcone : ({sub'.emb u₁, sub'.emb u₂} : Finset V) ∈ S.cones := by
      simpa [Finset.map_insert, Finset.map_singleton] using (sub'.cones_iff {u₁, u₂}).mp hu₁₂
    have h := hres i hi j hj (sub'.emb u₁) (sub'.emb u₂) hcone
    dsimp only at h ⊢
    rwa [← hZ_eq u₁ i, ← hZ_eq u₁ j, ← hZ_eq u₂ i, ← hZ_eq u₂ j] at h
  have hrestr_delta : sub'.restr (conormalDelta seq).1 = (conormalDelta seq').1 := by
    change sub'.restr (seq.pull (SimplicialFan.prodClass (bergmanAlpha M₁) 0).1) =
      seq'.pull (SimplicialFan.prodClass (bergmanAlpha M₁T) 0).1
    rw [subfan_restr_comp_pull sub sub' seq seq' hrc1 hrc2]
    congr 1
    change sub.restr (SimplicialFan.prodInlHom _ _ (bergmanAlpha M₁).1 +
        SimplicialFan.prodInrHom _ _ 0) =
      SimplicialFan.prodInlHom _ _ (bergmanAlpha M₁T).1 + SimplicialFan.prodInrHom _ _ 0
    rw [map_add, truncProdSubfan_restr_prodInl, truncProdSubfan_restr_prodInr,
      truncPull_bergmanAlpha M₁ hr]
  have hrestr_gamma : sub'.restr (conormalGamma seq E e₀).1 = (conormalGamma seq' E e₀).1 := by
    let _ : Nonempty E := ⟨e₀⟩
    rw [conormalGamma_val, conormalGamma_val, map_sum]
    have hsub : (∑ w : V, sub'.restr ((subdivZReal seq E w e₀ -
          Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)) • S.rayClass w)) =
        ∑ w ∈ Finset.univ.map sub'.emb, sub'.restr ((subdivZReal seq E w e₀ -
          Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)) • S.rayClass w) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
      have hnot : ∀ u : V', sub'.emb u ≠ w := fun u hu ↦
        hw (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, hu⟩)
      rw [map_smul, sub'.restr_rayClass_of_not_mem hnot, smul_zero]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, sub'.restr_rayClass_emb]
    have hZfn : subdivZReal seq E (sub'.emb u) = subdivZReal seq' E u := by
      ext j; simp only [subdivZReal_apply, hZ_eq u j.1]
    rw [hZfn]
  refine ⟨V', ‹_›, ‹_›, S', seq', hres', ?_⟩
  have hab_pred : a + b = S.dim - 1 := by omega
  let y : S.piece (S.dim - 1) :=
    ⟨(conormalDelta seq).1 ^ a * (conormalGamma seq E e₀).1 ^ b,
      hab_pred ▸ SetLike.GradedMul.mul_mem
        (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalDelta seq).2 a)
        (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 b)⟩
  have hL : (⟨(conormalDelta seq).1 ^ (a + 1) * (conormalGamma seq E e₀).1 ^ b,
      hab ▸ SetLike.GradedMul.mul_mem
        (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalDelta seq).2 (a + 1))
        (GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 b)⟩ : S.piece S.dim) =
      ⟨(conormalDelta seq).1 * y.1, by
        have h1 := SetLike.GradedMul.mul_mem (conormalDelta seq).2 y.2
        have hpos : 1 ≤ S.dim := by omega
        rwa [Nat.add_sub_of_le hpos] at h1⟩ := by
    apply Subtype.ext
    change (conormalDelta seq).1 ^ (a + 1) * (conormalGamma seq E e₀).1 ^ b =
      (conormalDelta seq).1 * ((conormalDelta seq).1 ^ a * (conormalGamma seq E e₀).1 ^ b)
    rw [pow_succ', mul_assoc]
  have hR : (⟨sub'.restr y.1, Eq.mp (congrArg (fun n ↦ sub'.restr y.1 ∈ S'.piece n)
        (by have := sub'.dim_add_one; omega)) (sub'.restr_mem_piece y.2)⟩ : S'.piece S'.dim) =
      ⟨(conormalDelta seq').1 ^ a * (conormalGamma seq' E e₀).1 ^ b, by
        have hab' : a + b = S'.dim := by have := sub'.dim_add_one; omega
        exact hab' ▸ SetLike.GradedMul.mul_mem
          (GradedAlgebra.pow_mem_of_mem_one S'.piece (conormalDelta seq').2 a)
          (GradedAlgebra.pow_mem_of_mem_one S'.piece (conormalGamma seq' E e₀).2 b)⟩ := by
    apply Subtype.ext
    change sub'.restr ((conormalDelta seq).1 ^ a * (conormalGamma seq E e₀).1 ^ b) =
      (conormalDelta seq').1 ^ a * (conormalGamma seq' E e₀).1 ^ b
    rw [map_mul, map_pow, map_pow, hrestr_delta, hrestr_gamma]
  exact ((congrArg (S.balancedDeg (isBalanced_conormal seq)) hL).trans (hcap' y)).trans
    (congrArg (S'.balancedDeg (isBalanced_conormal seq')) hR)

/-- Membership of `x^a * y^b` in `S.piece S.dim` whenever `a + b = S.dim`. -/
lemma pow_mul_pow_mem_piece {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    {x y : S.piece 1} {a b : ℕ} (hab : a + b = S.dim) :
    x.1 ^ a * y.1 ^ b ∈ S.piece S.dim :=
  hab ▸ SetLike.GradedMul.mul_mem
    (GradedAlgebra.pow_mem_of_mem_one S.piece x.2 a)
    (GradedAlgebra.pow_mem_of_mem_one S.piece y.2 b)

private lemma conormal_trunc_cast {M₁ T M₂ : Matroid α} (hEq : T = M₁) :
    ∀ [M₁.Loopless] [T.Loopless] [M₂.Loopless] {V : Type} [Fintype V] [DecidableEq V]
      {S : SimplicialFan V}
      (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
      {E : Finset α}, ResolvesOn seq E → ∀ (e₀ : E) (r : ℝ),
      r = S.balancedDeg (isBalanced_conormal seq)
        ⟨(conormalGamma seq E e₀).1 ^ S.dim,
          GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ →
      ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (S' : SimplicialFan V')
        (seq' : SimplicialFan.SubdivSeq ((bergmanFan T).prod (bergmanFan M₂)) S'),
        ResolvesOn seq' E ∧
        r = S'.balancedDeg (isBalanced_conormal seq')
          ⟨(conormalGamma seq' E e₀).1 ^ S'.dim,
            GradedAlgebra.pow_mem_of_mem_one S'.piece (conormalGamma seq' E e₀).2 S'.dim⟩ := by
  subst hEq
  intro inst1 inst2 _ V instFV instDV S seq E hres e₀ r hr
  have hinst : inst1 = inst2 := Subsingleton.elim _ _
  subst hinst
  exact ⟨V, instFV, instDV, S, seq, hres, hr⟩

/-- Iterated truncation cap-product reduction: for `m < M₁.rank` and `m ≤ S.dim`,
`deg_S(δ^m · γ^{S.dim - m})` equals `deg_{S'}(γ'^{S'.dim})` on a resolved subdivision `S'` of
`(bergmanFan (M₁.truncateTo (M₁.rank - m))) × (bergmanFan M₂)`. -/
theorem exists_trunc_conormal_eq :
    ∀ (m : ℕ) {M₁ M₂ : Matroid α} [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
      (_ : m < M₁.rank) {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
      (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
      {E : Finset α}, ResolvesOn seq E → ∀ (e₀ : E) (hm_le : m ≤ S.dim),
      let _ : (M₁.truncateTo (M₁.rank - m)).Loopless := truncateTo_loopless M₁ (by omega)
      let _ : (M₁.truncateTo (M₁.rank - m)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - m)
      ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (S' : SimplicialFan V')
        (seq' : SimplicialFan.SubdivSeq
          ((bergmanFan (M₁.truncateTo (M₁.rank - m))).prod (bergmanFan M₂)) S'),
        ResolvesOn seq' E ∧
        S.balancedDeg (isBalanced_conormal seq)
          ⟨(conormalDelta seq).1 ^ m * (conormalGamma seq E e₀).1 ^ (S.dim - m),
            pow_mul_pow_mem_piece (Nat.add_sub_of_le hm_le)⟩ =
        S'.balancedDeg (isBalanced_conormal seq')
          ⟨(conormalGamma seq' E e₀).1 ^ S'.dim,
            GradedAlgebra.pow_mem_of_mem_one S'.piece (conormalGamma seq' E e₀).2 S'.dim⟩
  | 0, M₁, M₂, _, _, _, _, V, _, _, S, seq, E, hres, e₀, hm_le => by
    dsimp only
    let _ : (M₁.truncateTo (M₁.rank - 0)).Loopless := truncateTo_loopless M₁ (by omega)
    have hEqM : M₁.truncateTo (M₁.rank - 0) = M₁ := by
      rw [Nat.sub_zero]; exact truncateTo_eq_self M₁ le_rfl
    refine conormal_trunc_cast hEqM seq hres e₀ _ ?_
    congr 1; apply Subtype.ext
    change (conormalDelta seq).1 ^ 0 * (conormalGamma seq E e₀).1 ^ (S.dim - 0) =
      (conormalGamma seq E e₀).1 ^ S.dim
    rw [pow_zero, one_mul, Nat.sub_zero]
  | m + 1, M₁, M₂, _, _, _, hm, V, _, _, S, seq, E, hres, e₀, hm_le => by
    dsimp only
    have hr2 : 2 ≤ M₁.rank := by omega
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    let T := M₁.truncateTo (M₁.rank - 1)
    obtain ⟨V₁, _, _, S₁, seq₁, hres₁, hstep⟩ :=
      exists_trunc_conormal_step hr2 seq hres e₀ (a := m) (b := S.dim - (m + 1)) (by omega)
    have hT_rk : T.rank = M₁.rank - 1 := by
      simp only [T, truncateTo_rank]; omega
    have hS₁_dim : S₁.dim = S.dim - 1 := by
      simp only [seq₁.dim_eq, seq.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim, truncateTo_rank]
      omega
    obtain ⟨V₂, _, _, S₂, seq₂, hres₂, hih⟩ :=
      exists_trunc_conormal_eq m (M₁ := T) (M₂ := M₂) (by omega) seq₁ hres₁ e₀ (by omega)
    have hTT : M₁.truncateTo (M₁.rank - (m + 1)) = T.truncateTo (T.rank - m) := by
      simp only [T, truncateTo_truncateTo, hT_rk]
      congr 1; omega
    have hmid : S₁.balancedDeg (isBalanced_conormal seq₁)
        ⟨(conormalDelta seq₁).1 ^ m * (conormalGamma seq₁ E e₀).1 ^ (S.dim - (m + 1)),
          pow_mul_pow_mem_piece (by omega)⟩ =
        S₁.balancedDeg (isBalanced_conormal seq₁)
          ⟨(conormalDelta seq₁).1 ^ m * (conormalGamma seq₁ E e₀).1 ^ (S₁.dim - m),
            pow_mul_pow_mem_piece (Nat.add_sub_of_le (by omega))⟩ := by
      congr 1; apply Subtype.ext
      change (conormalDelta seq₁).1 ^ m * (conormalGamma seq₁ E e₀).1 ^ (S.dim - (m + 1)) =
        (conormalDelta seq₁).1 ^ m * (conormalGamma seq₁ E e₀).1 ^ (S₁.dim - m)
      congr 2; omega
    let _ : (M₁.truncateTo (M₁.rank - (m + 1))).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (T.truncateTo (T.rank - m)).Loopless := truncateTo_loopless T (by omega)
    exact conormal_trunc_cast hTT seq₂ hres₂ e₀ _ ((hstep.trans hmid).trans hih)

/-- Vanishing above rank: whenever `M₁.rank ≤ m ≤ S.dim`, `deg_S(δ^m · γ^{S.dim - m}) = 0`. -/
theorem balancedDeg_conormalDelta_pow_mul_gamma_eq_zero_of_rank_le :
    ∀ (r : ℕ) {M₁ M₂ : Matroid α} [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless],
      M₁.rank = r → ∀ {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
      (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S)
      {E : Finset α}, ResolvesOn seq E → ∀ (e₀ : E) {m : ℕ},
      M₁.rank ≤ m → ∀ (hm_le : m ≤ S.dim),
      S.balancedDeg (isBalanced_conormal seq)
        ⟨(conormalDelta seq).1 ^ m * (conormalGamma seq E e₀).1 ^ (S.dim - m),
          pow_mul_pow_mem_piece (Nat.add_sub_of_le hm_le)⟩ = 0
  | 0, M₁, _, _, _, _, hr, _, _, _, _, _, _, _, _, _, _, _ => by
    have := one_le_rank_of_loopless_nonempty M₁
    omega
  | 1, M₁, M₂, _, _, _, hr, V, _, _, S, seq, E, _, e₀, m, hm_ge, hm_le => by
    have hdim0 : (bergmanFan M₁).dim = 0 := by rw [bergmanFan_dim, hr]
    have hEmp : IsEmpty (BergmanRay M₁) := SimplicialFan.isEmpty_of_dim_zero hdim0
    have hα0 : (bergmanAlpha M₁).1 = 0 := by
      obtain ⟨e, he⟩ := M₁.ground_nonempty
      rw [bergmanAlpha_eq_at M₁ he, bergmanAlphaAt_val]
      exact Finset.sum_eq_zero fun F _ ↦ hEmp.elim F
    have hδ0 : (conormalDelta seq).1 = 0 := by
      change seq.pull (SimplicialFan.prodInlHom _ _ (bergmanAlpha M₁).1 +
        SimplicialFan.prodInrHom _ _ 0) = 0
      rw [hα0, map_zero, map_zero, add_zero, map_zero]
    have harg0 : (⟨(conormalDelta seq).1 ^ m * (conormalGamma seq E e₀).1 ^ (S.dim - m),
        pow_mul_pow_mem_piece (Nat.add_sub_of_le hm_le)⟩ : S.piece S.dim) = 0 := by
      apply Subtype.ext
      change (conormalDelta seq).1 ^ m * (conormalGamma seq E e₀).1 ^ (S.dim - m) = 0
      rw [hδ0, zero_pow (by omega), zero_mul]
    rw [harg0, map_zero]
  | r + 2, M₁, M₂, _, _, _, hr, V, _, _, S, seq, E, hres, e₀, m, hm_ge, hm_le => by
    have hr2 : 2 ≤ M₁.rank := by omega
    have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Loopless := truncateTo_loopless M₁ (by omega)
    let _ : (M₁.truncateTo (M₁.rank - 1)).Nonempty := truncateTo_nonempty M₁ (M₁.rank - 1)
    let T := M₁.truncateTo (M₁.rank - 1)
    obtain ⟨V₁, _, _, S₁, seq₁, hres₁, hstep⟩ :=
      exists_trunc_conormal_step hr2 seq hres e₀ (a := m') (b := S.dim - (m' + 1)) (by omega)
    have hT_rk : T.rank = r + 1 := by simp only [T, truncateTo_rank, hr]; omega
    have hS₁_dim : S₁.dim = S.dim - 1 := by
      simp only [seq₁.dim_eq, seq.dim_eq, SimplicialFan.prod_dim, bergmanFan_dim,
        truncateTo_rank, hr]
      omega
    have hih := balancedDeg_conormalDelta_pow_mul_gamma_eq_zero_of_rank_le (r + 1)
      (M₁ := T) (M₂ := M₂) hT_rk seq₁ hres₁ e₀ (m := m') (by omega) (by omega)
    rw [hstep]
    convert hih using 2
    apply Subtype.ext
    change (conormalDelta seq₁).1 ^ m' * (conormalGamma seq₁ E e₀).1 ^ (S.dim - (m' + 1)) =
      (conormalDelta seq₁).1 ^ m' * (conormalGamma seq₁ E e₀).1 ^ (S₁.dim - m')
    congr 2; omega

end TruncationReduction

/-! ### 4. Rank-`1` Base Cases for `deg_S(γ^{S.dim})` -/

section RankOneBaseCases

/-- **Left Rank-1 Base Case**: if `M₁.rank = 1` and `E ⊆ M₂.E` spans `M₂`
(`M₂.rk E = M₂.rank`), then `deg_S(γ^{S.dim}) = 1`. -/
theorem balancedDeg_conormalGamma_pow_of_rank_one_left {M₁ M₂ : Matroid α}
    [M₁.Loopless] [M₂.Loopless] [M₂.Nonempty]
    (hr₁ : M₁.rank = 1) {E : Finset α} (hE₂ : (E : Set α) ⊆ M₂.E)
    (hspan₂ : M₂.rk (E : Set α) = M₂.rank) (e₀ : E)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S) :
    S.balancedDeg (isBalanced_conormal seq)
      ⟨(conormalGamma seq E e₀).1 ^ S.dim,
        GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ = 1 := by
  have hdim₁ : (bergmanFan M₁).dim = 0 := by rw [bergmanFan_dim, hr₁]
  have hEmp₁ : IsEmpty (BergmanRay M₁) := SimplicialFan.isEmpty_of_dim_zero hdim₁
  let _ : Nonempty E := ⟨e₀⟩
  have hmin0 : ∀ w : V,
      Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w) = 0 := by
    intro w
    apply le_antisymm
    · obtain ⟨σ₀, hσ₀, hsupp⟩ := seq.exists_cone_support (S.singleton_mem w)
      have hσ₂ : SimplicialFan.rightPart σ₀ ∈ (bergmanFan M₂).cones :=
        ((SimplicialFan.mem_prod_cones_iff (bergmanFan M₁) (bergmanFan M₂)).mp hσ₀).2
      have hex_j : ∃ j : E, ∀ G ∈ SimplicialFan.rightPart σ₀, j.1 ∉ G.val := by
        by_cases hne : (SimplicialFan.rightPart σ₀).Nonempty
        · obtain ⟨Gmax, hGmax, hmax⟩ :=
            exists_max_of_isFlatChain ((mem_bergmanFan_cones_iff M₂).mp hσ₂) hne
          have hnot_sub : ¬((E : Set α) ⊆ (Gmax.val : Set α)) := fun hsub ↦ by
            have hle := M₂.rk_mono hsub
            have hlt := Gmax.rk_lt_rank
            omega
          rw [Set.not_subset] at hnot_sub
          obtain ⟨j, hjE, hjG⟩ := hnot_sub
          refine ⟨⟨j, hjE⟩, fun G hG hjG' ↦ hjG (hmax G hG hjG')⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨e₀, fun G hG ↦ by rw [hne] at hG; exact absurd hG (Finset.notMem_empty G)⟩
      obtain ⟨j, hj⟩ := hex_j
      have hZj0 : subdivZ seq w j.1 = 0 := by
        rw [subdivZ_eq_add, subdivX_eq_sum_left, subdivY_eq_sum_right]
        have hX0 : ∑ F : BergmanRay M₁,
            seq.rayCoeff w (Sum.inl F) * (if j.1 ∈ F.val then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun F _ ↦ hEmp₁.elim F
        have hY0 : ∑ G : BergmanRay M₂,
            seq.rayCoeff w (Sum.inr G) * (if j.1 ∈ G.val then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun G _ ↦ ?_
          by_cases hrc : seq.rayCoeff w (Sum.inr G) = 0
          · rw [hrc, zero_mul]
          · have hGmem : G ∈ SimplicialFan.rightPart σ₀ :=
              SimplicialFan.mem_rightPart.mpr
                (hsupp w (Finset.mem_singleton_self w) (Sum.inr G) hrc)
            simp [hj G hGmem]
        omega
      calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)
          ≤ subdivZReal seq E w j := Finset.inf'_le (subdivZReal seq E w) (Finset.mem_univ j)
        _ = 0 := by rw [subdivZReal_apply, hZj0, Nat.cast_zero]
    · refine Finset.le_inf' Finset.univ_nonempty (subdivZReal seq E w) fun j _ ↦ ?_
      exact Nat.cast_nonneg _
  have hγ_eq : (conormalGamma seq E e₀).1 =
      seq.pull (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂) (bergmanAlpha M₂).1) := by
    rw [conormalGamma_val, bergmanAlpha_eq_at M₂ (hE₂ e₀.2), bergmanAlphaAt_val, map_sum, map_sum]
    have hRHS : (∑ G : BergmanRay M₂,
        seq.pull (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂)
          ((if e₀.1 ∈ G.val then (1 : ℝ) else 0) • (bergmanFan M₂).rayClass G))) =
        ∑ w : V, (∑ G : BergmanRay M₂,
          (seq.rayCoeff w (Sum.inr G) : ℝ) * (if e₀.1 ∈ G.val then (1 : ℝ) else 0)) •
            S.rayClass w := by
      have h1 : ∀ G : BergmanRay M₂,
          seq.pull (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂)
            ((if e₀.1 ∈ G.val then (1 : ℝ) else 0) • (bergmanFan M₂).rayClass G)) =
          ∑ w : V, ((seq.rayCoeff w (Sum.inr G) : ℝ) *
            (if e₀.1 ∈ G.val then (1 : ℝ) else 0)) • S.rayClass w := fun G ↦ by
        rw [map_smul, map_smul, SimplicialFan.prodInrHom_rayClass, seq.pull_rayClass,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [smul_smul, mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_smul]
    rw [hRHS]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmin0 w, sub_zero, subdivZReal_apply, subdivZ_eq_add, subdivX_eq_sum_left,
      subdivY_eq_sum_right]
    have hX0 : ∑ F : BergmanRay M₁,
        seq.rayCoeff w (Sum.inl F) * (if e₀.1 ∈ F.val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun F _ ↦ hEmp₁.elim F
    rw [hX0, zero_add, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [Nat.cast_mul]; split_ifs <;> simp
  let e := SimplicialFan.FanIso.prodZeroLeft (bergmanFan M₁) (bergmanFan M₂) hdim₁
  have he_inr : ∀ b : (bergmanFan M₂).ChowRing,
      e.chowEquiv (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂) b) = b := by
    have hhom : e.chowEquiv.toAlgHom.comp
        (SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂)) = AlgHom.id ℝ _ := by
      refine (bergmanFan M₂).chowRing_algHom_ext fun G ↦ ?_
      change e.chowEquiv (SimplicialFan.prodInrHom _ _ ((bergmanFan M₂).rayClass G)) =
        (bergmanFan M₂).rayClass G
      rw [SimplicialFan.prodInrHom_rayClass, e.chowEquiv_rayClass]
      rfl
    exact AlgHom.congr_fun hhom
  let x₀ : ((bergmanFan M₁).prod (bergmanFan M₂)).piece
      ((bergmanFan M₁).prod (bergmanFan M₂)).dim :=
    ⟨(SimplicialFan.prodInrHom (bergmanFan M₁) (bergmanFan M₂) (bergmanAlpha M₂).1) ^
        ((bergmanFan M₁).prod (bergmanFan M₂)).dim,
      GradedAlgebra.pow_mem_of_mem_one _
        (SimplicialFan.prodInrHom_mem_piece _ _ (bergmanAlpha M₂).2) _⟩
  have h1 : S.balancedDeg (isBalanced_conormal seq)
      ⟨(conormalGamma seq E e₀).1 ^ S.dim,
        GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ =
      ((bergmanFan M₁).prod (bergmanFan M₂)).balancedDeg
        ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂)) x₀ := by
    rw [← seq.balancedDeg_pull ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂)) x₀]
    congr 1; apply Subtype.ext
    change (conormalGamma seq E e₀).1 ^ S.dim = seq.pull x₀.1
    rw [hγ_eq, ← map_pow, seq.dim_eq]
  rw [h1]
  have h2 := SimplicialFan.balancedDeg_fanIso e
    ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂))
    (isBalanced_bergmanFan M₂) x₀
  rw [← h2]
  have h3 : (⟨e.chowEquiv x₀.1, e.dim_eq ▸ e.chowEquiv_mem_piece x₀.2⟩ :
      (bergmanFan M₂).piece (bergmanFan M₂).dim) =
      ⟨(bergmanAlpha M₂).1 ^ (bergmanFan M₂).dim,
        GradedAlgebra.pow_mem_of_mem_one (bergmanFan M₂).piece (bergmanAlpha M₂).2 _⟩ := by
    apply Subtype.ext
    change e.chowEquiv _ = _
    rw [map_pow, he_inr, e.dim_eq]
  rw [h3]
  exact balancedDeg_bergmanAlpha_pow M₂

/-- **Right Rank-1 Base Case**: if `M₂.rank = 1` and `E ⊆ M₁.E` spans `M₁`
(`M₁.rk E = M₁.rank`), then `deg_S(γ^{S.dim}) = 1`. -/
theorem balancedDeg_conormalGamma_pow_of_rank_one_right {M₁ M₂ : Matroid α}
    [M₁.Loopless] [M₁.Nonempty] [M₂.Loopless]
    (hr₂ : M₂.rank = 1) {E : Finset α} (hE₁ : (E : Set α) ⊆ M₁.E)
    (hspan₁ : M₁.rk (E : Set α) = M₁.rank) (e₀ : E)
    {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (seq : SimplicialFan.SubdivSeq ((bergmanFan M₁).prod (bergmanFan M₂)) S) :
    S.balancedDeg (isBalanced_conormal seq)
      ⟨(conormalGamma seq E e₀).1 ^ S.dim,
        GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ = 1 := by
  have hdim₂ : (bergmanFan M₂).dim = 0 := by rw [bergmanFan_dim, hr₂]
  have hEmp₂ : IsEmpty (BergmanRay M₂) := SimplicialFan.isEmpty_of_dim_zero hdim₂
  let _ : Nonempty E := ⟨e₀⟩
  have hmin0 : ∀ w : V,
      Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w) = 0 := by
    intro w
    apply le_antisymm
    · obtain ⟨σ₀, hσ₀, hsupp⟩ := seq.exists_cone_support (S.singleton_mem w)
      have hσ₁ : SimplicialFan.leftPart σ₀ ∈ (bergmanFan M₁).cones :=
        ((SimplicialFan.mem_prod_cones_iff (bergmanFan M₁) (bergmanFan M₂)).mp hσ₀).1
      have hex_j : ∃ j : E, ∀ F ∈ SimplicialFan.leftPart σ₀, j.1 ∉ F.val := by
        by_cases hne : (SimplicialFan.leftPart σ₀).Nonempty
        · obtain ⟨Fmax, hFmax, hmax⟩ :=
            exists_max_of_isFlatChain ((mem_bergmanFan_cones_iff M₁).mp hσ₁) hne
          have hnot_sub : ¬((E : Set α) ⊆ (Fmax.val : Set α)) := fun hsub ↦ by
            have hle := M₁.rk_mono hsub
            have hlt := Fmax.rk_lt_rank
            omega
          rw [Set.not_subset] at hnot_sub
          obtain ⟨j, hjE, hjF⟩ := hnot_sub
          refine ⟨⟨j, hjE⟩, fun F hF hjF' ↦ hjF (hmax F hF hjF')⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨e₀, fun F hF ↦ by rw [hne] at hF; exact absurd hF (Finset.notMem_empty F)⟩
      obtain ⟨j, hj⟩ := hex_j
      have hZj0 : subdivZ seq w j.1 = 0 := by
        rw [subdivZ_eq_add, subdivX_eq_sum_left, subdivY_eq_sum_right]
        have hY0 : ∑ G : BergmanRay M₂,
            seq.rayCoeff w (Sum.inr G) * (if j.1 ∈ G.val then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun G _ ↦ hEmp₂.elim G
        have hX0 : ∑ F : BergmanRay M₁,
            seq.rayCoeff w (Sum.inl F) * (if j.1 ∈ F.val then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun F _ ↦ ?_
          by_cases hrc : seq.rayCoeff w (Sum.inl F) = 0
          · rw [hrc, zero_mul]
          · have hFmem : F ∈ SimplicialFan.leftPart σ₀ :=
              SimplicialFan.mem_leftPart.mpr (hsupp w (Finset.mem_singleton_self w) (Sum.inl F) hrc)
            simp [hj F hFmem]
        omega
      calc Finset.univ.inf' Finset.univ_nonempty (subdivZReal seq E w)
          ≤ subdivZReal seq E w j := Finset.inf'_le (subdivZReal seq E w) (Finset.mem_univ j)
        _ = 0 := by rw [subdivZReal_apply, hZj0, Nat.cast_zero]
    · refine Finset.le_inf' Finset.univ_nonempty (subdivZReal seq E w) fun j _ ↦ ?_
      exact Nat.cast_nonneg _
  have hγ_eq : (conormalGamma seq E e₀).1 =
      seq.pull (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂) (bergmanAlpha M₁).1) := by
    rw [conormalGamma_val, bergmanAlpha_eq_at M₁ (hE₁ e₀.2), bergmanAlphaAt_val, map_sum, map_sum]
    have hRHS : (∑ F : BergmanRay M₁,
        seq.pull (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂)
          ((if e₀.1 ∈ F.val then (1 : ℝ) else 0) • (bergmanFan M₁).rayClass F))) =
        ∑ w : V, (∑ F : BergmanRay M₁,
          (seq.rayCoeff w (Sum.inl F) : ℝ) * (if e₀.1 ∈ F.val then (1 : ℝ) else 0)) •
            S.rayClass w := by
      have h1 : ∀ F : BergmanRay M₁,
          seq.pull (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂)
            ((if e₀.1 ∈ F.val then (1 : ℝ) else 0) • (bergmanFan M₁).rayClass F)) =
          ∑ w : V, ((seq.rayCoeff w (Sum.inl F) : ℝ) *
            (if e₀.1 ∈ F.val then (1 : ℝ) else 0)) • S.rayClass w := fun F ↦ by
        rw [map_smul, map_smul, SimplicialFan.prodInlHom_rayClass, seq.pull_rayClass,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [smul_smul, mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_smul]
    rw [hRHS]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmin0 w, sub_zero, subdivZReal_apply, subdivZ_eq_add, subdivX_eq_sum_left,
      subdivY_eq_sum_right]
    have hY0 : ∑ G : BergmanRay M₂,
        seq.rayCoeff w (Sum.inr G) * (if e₀.1 ∈ G.val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun G _ ↦ hEmp₂.elim G
    rw [hY0, add_zero, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [Nat.cast_mul]; split_ifs <;> simp
  let e := SimplicialFan.FanIso.prodZeroRight (bergmanFan M₁) (bergmanFan M₂) hdim₂
  have he_inl : ∀ a : (bergmanFan M₁).ChowRing,
      e.chowEquiv (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂) a) = a := by
    have hhom : e.chowEquiv.toAlgHom.comp
        (SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂)) = AlgHom.id ℝ _ := by
      refine (bergmanFan M₁).chowRing_algHom_ext fun F ↦ ?_
      change e.chowEquiv (SimplicialFan.prodInlHom _ _ ((bergmanFan M₁).rayClass F)) =
        (bergmanFan M₁).rayClass F
      rw [SimplicialFan.prodInlHom_rayClass, e.chowEquiv_rayClass]
      rfl
    exact AlgHom.congr_fun hhom
  let x₀ : ((bergmanFan M₁).prod (bergmanFan M₂)).piece
      ((bergmanFan M₁).prod (bergmanFan M₂)).dim :=
    ⟨(SimplicialFan.prodInlHom (bergmanFan M₁) (bergmanFan M₂) (bergmanAlpha M₁).1) ^
        ((bergmanFan M₁).prod (bergmanFan M₂)).dim,
      GradedAlgebra.pow_mem_of_mem_one _
        (SimplicialFan.prodInlHom_mem_piece _ _ (bergmanAlpha M₁).2) _⟩
  have h1 : S.balancedDeg (isBalanced_conormal seq)
      ⟨(conormalGamma seq E e₀).1 ^ S.dim,
        GradedAlgebra.pow_mem_of_mem_one S.piece (conormalGamma seq E e₀).2 S.dim⟩ =
      ((bergmanFan M₁).prod (bergmanFan M₂)).balancedDeg
        ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂)) x₀ := by
    rw [← seq.balancedDeg_pull ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂)) x₀]
    congr 1; apply Subtype.ext
    change (conormalGamma seq E e₀).1 ^ S.dim = seq.pull x₀.1
    rw [hγ_eq, ← map_pow, seq.dim_eq]
  rw [h1]
  have h2 := SimplicialFan.balancedDeg_fanIso e
    ((isBalanced_bergmanFan M₁).prod (isBalanced_bergmanFan M₂))
    (isBalanced_bergmanFan M₁) x₀
  rw [← h2]
  have h3 : (⟨e.chowEquiv x₀.1, e.dim_eq ▸ e.chowEquiv_mem_piece x₀.2⟩ :
      (bergmanFan M₁).piece (bergmanFan M₁).dim) =
      ⟨(bergmanAlpha M₁).1 ^ (bergmanFan M₁).dim,
        GradedAlgebra.pow_mem_of_mem_one (bergmanFan M₁).piece (bergmanAlpha M₁).2 _⟩ := by
    apply Subtype.ext
    change e.chowEquiv _ = _
    rw [map_pow, he_inl, e.dim_eq]
  rw [h3]
  exact balancedDeg_bergmanAlpha_pow M₁

end RankOneBaseCases

end Matroid
