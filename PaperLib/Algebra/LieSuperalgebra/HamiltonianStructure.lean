module

public import PaperLib.Algebra.LieSuperalgebra.Hamiltonian

/-!
# Explicit Monomial Basis and Structure of Modular Hamiltonian Lie Superalgebras

Constructs the monomial `R`-basis of `H_R(2k, 2t; t)` indexed by `TruncHamiltonianIndex`, proves
the super-divergence identity for `{·, ·}`, defines degree-`-1` generators, quadratic elements, and
the standard toral subalgebra `T_H` with its exact toral weight formula, and proves
`Z_H(H_{-1}) = H_{-1}`, `[H, H] = H`, and `Z(H) = 0`.

## Main declarations

- Basis: `TruncHamiltonianIndex`, `repr_specialDeriv_top_eq_zero`,
  `poissonBracket_eq_sum_specialDeriv_of_mem`, `repr_poissonBracket_top_eq_zero`,
  `hamiltonianMap_monomial_mem_truncHamiltonian`, `mem_truncHamiltonian_iff`,
  `existsUnique_preimage_of_mem_truncHamiltonian`, `truncHamiltonianBasis`,
  `truncHamiltonianGradedPart_le_truncHamiltonian`.
- Elements & Toral API: `truncHamiltonianGenElem`, `eq_of_smul_truncHamiltonianGenElem_eq`,
  `truncHamiltonianQuadElem`, `toralElem`, `toralElemSub`, `toralHamiltonianSubmodule`,
  `toralWeight`, `wittBracket_toralElem_monomial`, `bracket_genElem_quadElem`.
- Structure & Witnesses: `mem_truncHamiltonianGradedPartSub_neg_one_iff`,
  `centralizer_truncHamiltonianGradedPartSub_neg_one`, `derived_truncHamiltonian_eq_top`,
  `center_truncHamiltonian_eq_bot`, `centralizer_derived_truncHamiltonian_eq_bot`,
  `truncHamiltonianGenElem_ne_zero`, `toralElemSub_ne_zero`, `nontrivial_truncHamiltonian`.
-/

namespace LieSuperalgebra
open Superalgebra
@[expose] public section

private lemma map_units_smul {F M N : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (c : R) (x : M) : u • (c • x) = c • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_left {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma repr_one_eq_single (R : Type*) [CommRing R] (m n : ℕ)
    (q : (Fin m → ℕ) × Finset (Fin n)) :
    (dpGrassmannBasis R m n).repr (1 : DividedPowerGrassmann R m n) q =
      if (0, (∅ : Finset (Fin n))) = q then 1 else 0 := by
  rw [← dpGrassmannMonomial_zero_empty R (m := m) (n := n), dpGrassmannBasis_repr_monomial]
  exact Finsupp.single_apply

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (F : Fin (2 * m) → M) :
    ∑ i : Fin (2 * m), F i = ∑ i : Fin m, (F ⟨i.val, by omega⟩ + F ⟨i.val + m, by omega⟩) := by
  let he : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  rw [Finset.sum_add_distrib, ← Equiv.sum_comp he.symm, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact Finset.sum_congr rfl fun i _ ↦ congrArg F (Fin.ext (by simp [he]))

private lemma sum_symplectic_pair_zero {M : Type*} [AddCommMonoid M] (k t : ℕ)
    (F : Fin (2 * k) ⊕ Fin (2 * t) → M) (h : ∀ y, F y + F (symplecticConj y) = 0) :
    ∑ y, F y = 0 := by
  rw [Fintype.sum_sum_type, sum_fin_two_mul k, sum_fin_two_mul t, Finset.sum_eq_zero fun i _ ↦ by
      have hi : halfShift (⟨i.val, by omega⟩ : Fin (2 * k)) = ⟨i.val + k, by omega⟩ :=
        Fin.ext (halfShift_of_lt i.isLt)
      simpa only [symplecticConj_inl, hi] using h (Sum.inl ⟨i.val, by omega⟩),
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : halfShift (⟨j.val, by omega⟩ : Fin (2 * t)) = ⟨j.val + t, by omega⟩ :=
        Fin.ext (halfShift_of_lt j.isLt)
      simpa only [symplecticConj_inr, hj] using h (Sum.inr ⟨j.val, by omega⟩), add_zero]

private lemma truncBound_ge_sub_one (p : ℕ) {m : ℕ} {t_vec : Fin m → ℕ}
    (hp : 0 < p) (ht : ∀ i, 0 < t_vec i) (i : Fin m) : p - 1 ≤ truncBound p t_vec i := by
  rw [truncBound_def]; have := Nat.pow_le_pow_right hp (ht i); rw [pow_one] at this; omega

private lemma sum_truncBound_ge_four {p k : ℕ} {t_vec : Fin (2 * k) → ℕ}
    (hp : 2 < p) (hk : 0 < k) (ht : ∀ i, 0 < t_vec i) :
    4 ≤ ∑ i : Fin (2 * k), truncBound p t_vec i := by
  have hle : ∑ _i : Fin (2 * k), 2 ≤ ∑ i : Fin (2 * k), truncBound p t_vec i :=
    Finset.sum_le_sum fun i _ ↦ by have := truncBound_ge_sub_one p (by omega) ht i; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; omega

private lemma isAbelianSubalgebra_span_range {R L ι : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (v : ι → L) (h : ∀ a b, LieSuperalgebra.bracket ℒ (v a) (v b) = 0) :
    IsAbelianSubalgebra ℒ (Submodule.span R (Set.range v)) := fun _ hx _ hy ↦ by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun c _ _ hc ↦ by simp [hc]) hx; rintro _ ⟨a, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun c _ _ hc ↦ by simp [hc]) hy; rintro _ ⟨b, rfl⟩; exact h a b

private lemma repr_map_eq_of_unique {R : Type*} [CommRing R] {m n : ℕ}
    (L : DividedPowerGrassmann R m n →ₗ[R] DividedPowerGrassmann R m n)
    (f : DividedPowerGrassmann R m n) (q p₀ : (Fin m → ℕ) × Finset (Fin n)) (c : R)
    (hL : ∀ r, (dpGrassmannBasis R m n).repr (L (dpGrassmannMonomial R r.1 r.2)) q =
      if r = p₀ then c else 0) :
    (dpGrassmannBasis R m n).repr (L f) q = (dpGrassmannBasis R m n).repr f p₀ * c := by
  conv_lhs => rw [← (dpGrassmannBasis R m n).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, dpGrassmannBasis_apply, hL, mul_ite,
    mul_zero, Finset.sum_ite_eq']
  split_ifs with hmem; · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]

private lemma repr_specialDeriv_inl {R : Type*} [CommRing R] {m n : ℕ} (i : Fin m)
    (f : DividedPowerGrassmann R m n) (β : Fin m → ℕ) (u : Finset (Fin n)) :
    (dpGrassmannBasis R m n).repr (specialDeriv R (Sum.inl i) f) (β, u) =
      (dpGrassmannBasis R m n).repr f (Function.update β i (β i + 1), u) := by
  rw [repr_map_eq_of_unique (specialDeriv R (Sum.inl i)) f (β, u)
    (Function.update β i (β i + 1), u) 1, mul_one]
  intro ⟨α, v⟩; dsimp only; rw [specialDeriv_inl_monomial]; split_ifs with hpos heq heq
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [dpGrassmannBasis_repr_monomial, Finsupp.single_apply, ite_eq_left]
    congr 1; ext l; by_cases hli : l = i <;> simp [hli]
  · rw [dpGrassmannBasis_repr_monomial, Finsupp.single_apply, ite_eq_right]
    intro hp; rcases Prod.mk.inj hp with ⟨hα, rfl⟩; apply heq; congr 1; ext l
    by_cases hli : l = i
    · subst hli; have := congrFun hα l; rw [Function.update_self] at this ⊢; omega
    · simpa [Function.update_of_ne hli] using congrFun hα l
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp at hpos
  · simp

private lemma repr_specialDeriv_inr {R : Type*} [CommRing R] {m n : ℕ} (j : Fin n)
    (f : DividedPowerGrassmann R m n) (α : Fin m → ℕ) {v : Finset (Fin n)} (hj : j ∉ v) :
    (dpGrassmannBasis R m n).repr (specialDeriv R (Sum.inr j) f) (α, v) =
      Finset.koszulSign (R := ℤ) v j • (dpGrassmannBasis R m n).repr f (α, insert j v) := by
  rw [repr_map_eq_of_unique (specialDeriv R (Sum.inr j)) f (α, v) (α, insert j v)
    (Finset.koszulSign (R := ℤ) v j • 1), zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
  intro ⟨β, w⟩; dsimp only; rw [specialDeriv_inr_monomial]; split_ifs with hjw heq heq
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [map_zsmul, Finsupp.smul_apply, dpGrassmannBasis_repr_monomial, Finset.erase_insert hj,
      Finsupp.single_eq_same, Finset.koszulSign_insert_self]
  · rw [map_zsmul, Finsupp.smul_apply, dpGrassmannBasis_repr_monomial, Finsupp.single_apply,
      ite_eq_right, smul_zero]
    intro hp; rcases Prod.mk.inj hp with ⟨rfl, hw⟩
    exact heq (by congr 1; rw [← Finset.insert_erase hjw, hw])
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact absurd (Finset.mem_insert_self j v) hjw
  · simp

/-! ### Part 1: Super-Divergence Identity and Explicit Monomial Basis of `H_R(2k, 2t; t)` -/
/-- Index type for the canonical monomial `R`-basis of `H_R(2k, 2t; t)`. -/
def TruncHamiltonianIndex (k t p : ℕ) (t_vec : Fin (2 * k) → ℕ) : Type :=
  {idx : (Fin (2 * k) → ℕ) × Finset (Fin (2 * t)) //
    IsTruncMultiIndex p t_vec idx.1 ∧ idx ≠ (0, ∅) ∧ idx ≠ (truncBound p t_vec, Finset.univ)}
section MonomialBasis
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}
/-- Every `D_y` kills the top monomial `(truncBound p t_vec, Finset.univ)` coefficient. -/
theorem repr_specialDeriv_top_eq_zero (y : Fin (2 * k) ⊕ Fin (2 * t))
    {h : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hh : h ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec) :
    (dpGrassmannBasis R (2 * k) (2 * t)).repr (specialDeriv R y h)
      (truncBound p t_vec, Finset.univ) = 0 := by
  rcases y with i | j
  · rw [repr_specialDeriv_inl]; by_contra hne
    have hi := hh _ _ hne i; rw [Function.update_self] at hi; omega
  · rw [repr_map_eq_of_unique (specialDeriv R (Sum.inr j)) h (truncBound p t_vec, Finset.univ)
      (0, ∅) 0, mul_zero]
    intro ⟨α, u⟩; dsimp only; rw [ite_self, specialDeriv_inr_monomial]; split_ifs with hju
    · rw [map_zsmul, Finsupp.smul_apply, dpGrassmannBasis_repr_monomial, Finsupp.single_apply,
        ite_eq_right, smul_zero]
      intro heq; exact Finset.notMem_erase j u ((Prod.mk.inj heq).2.symm ▸ Finset.mem_univ j)
    · simp

/-- Super-divergence identity: `{f, g}` is a sum of total derivations `D_y(D_{y'}f * g)`. -/
theorem poissonBracket_eq_sum_specialDeriv_of_mem {a : ZMod 2}
    {f : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ dpGrassmannGrading R (2 * k) (2 * t) a)
    (g : DividedPowerGrassmann R (2 * k) (2 * t)) :
    poissonBracket R f g = ∑ y : Fin (2 * k) ⊕ Fin (2 * t),
      symplecticSign R (symplecticConj y) • koszulSign (varParity y) (varParity y) •
        specialDeriv R y (specialDeriv R (symplecticConj y) f * g) := by
  have hsign : ∀ q a : ZMod 2, koszulSign q q * koszulSign q (a + q) = koszulSign q a := by decide
  have hdiag : ∀ q : ZMod 2, koszulSign q q = koszulSign q 1 := by decide
  conv_rhs => arg 2; ext y; rw [(isSuperderivation_specialDeriv R y).leibniz
    (by simpa only [varParity_symplecticConj] using
      (isSuperderivation_specialDeriv R (symplecticConj y)).map_mem hf) g,
    smul_add, smul_add, smul_smul, hsign]
  rw [Finset.sum_add_distrib, ← poissonBracket_apply_of_mem hf g,
    sum_symplectic_pair_zero k t _ fun y ↦ by
      rw [symplecticConj_symplecticConj, varParity_symplecticConj,
        specialDeriv_comp_comm R (symplecticConj y) y f, varParity_symplecticConj,
        units_smul_mul_left, smul_smul, koszulSign_mul_self, one_smul, hdiag,
        ← units_smul_comm_smul, ← smul_assoc, symplecticSign_symplecticConj, neg_smul,
        neg_add_cancel], zero_add]

/-- The top monomial `(truncBound p t_vec, Finset.univ)` coefficient of `{f, g}` vanishes. -/
theorem repr_poissonBracket_top_eq_zero [Fact p.Prime] [CharP R p]
    {f g : DividedPowerGrassmann R (2 * k) (2 * t)}
    (hf : f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec)
    (hg : g ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec) :
    (dpGrassmannBasis R (2 * k) (2 * t)).repr (poissonBracket R f g)
      (truncBound p t_vec, Finset.univ) = 0 := by
  have hhom : ∀ {a : ZMod 2} {u : DividedPowerGrassmann R (2 * k) (2 * t)},
      u ∈ dpGrassmannGrading R (2 * k) (2 * t) a →
      u ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec →
      (dpGrassmannBasis R (2 * k) (2 * t)).repr (poissonBracket R u g)
        (truncBound p t_vec, Finset.univ) = 0 := fun {_ u} hua hut ↦ by
    rw [poissonBracket_eq_sum_specialDeriv_of_mem hua g, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun y _ ↦ by
      rw [map_smul, map_units_smul, Finsupp.smul_apply, Finsupp.smul_apply,
        repr_specialDeriv_top_eq_zero y
          (mul_mem_truncDPGrassmannSubmodule (specialDeriv_mem_truncDPGrassmannSubmodule _ hut) hg),
        smul_zero, smul_zero]
  rw [← proj_zero_add_proj_one (dpGrassmannGrading R (2 * k) (2 * t)) f, map_add,
    LinearMap.add_apply, map_add, Finsupp.add_apply,
    hhom (proj_mem _ 0 f) (proj_mem_truncDPGrassmannSubmodule 0 hf),
    hhom (proj_mem _ 1 f) (proj_mem_truncDPGrassmannSubmodule 1 hf), add_zero]

/-- Action of `D_H(x_y)` on `D_H(x^(α) x^u)` under `wittBracket`. -/
theorem wittBracket_genVar_monomial (y : Fin (2 * k) ⊕ Fin (2 * t))
    (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))) :
    wittBracket R (hamiltonianMap R (genVar R y))
      (hamiltonianMap R (dpGrassmannMonomial R α u)) =
      (-symplecticSign R (symplecticConj y)) •
        hamiltonianMap R (specialDeriv R (symplecticConj y) (dpGrassmannMonomial R α u)) := by
  rw [wittBracket_hamiltonianMap, poissonBracket_genVar, map_smul]

/-- Every non-top truncated monomial `D_H(x^(α) x^u)` lies in `truncHamiltonian R t p t_vec`. -/
theorem hamiltonianMap_monomial_mem_truncHamiltonian (hp : 1 < p) (ht_vec : ∀ i, 0 < t_vec i)
    {α : Fin (2 * k) → ℕ} {u : Finset (Fin (2 * t))}
    (hα : IsTruncMultiIndex p t_vec α) (hne : (α, u) ≠ (truncBound p t_vec, Finset.univ)) :
    hamiltonianMap R (dpGrassmannMonomial R α u) ∈ truncHamiltonian R t p t_vec := by
  by_cases hαtop : α = truncBound p t_vec
  · obtain ⟨j, hj⟩ : ∃ j : Fin (2 * t), j ∉ u := by
      by_contra hall; push Not at hall
      exact hne (Prod.ext hαtop (Finset.eq_univ_iff_forall.mpr hall))
    have hbr := hamiltonianMap_poissonBracket_mem_truncHamiltonian (R := R) (p := p)
      (t_vec := t_vec) (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule
        (isTruncMultiIndex_zero p t_vec) {halfShift j})
      (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule hα (insert j u))
    rw [← genVar_inr, poissonBracket_genVar, symplecticConj_inr, halfShift_halfShift,
      symplecticSign_inr, specialDeriv_inr_monomial, ite_eq_left (Finset.mem_insert_self j u),
      Finset.erase_insert hj, Finset.koszulSign_insert_self, map_smul, map_zsmul] at hbr
    simpa only [smul_comm (Finset.koszulSign (R := ℤ) u j) (-1 : R),
      ← mul_smul (Finset.koszulSign (R := ℤ) u j), Finset.koszulSign_mul_self, one_smul,
      smul_smul, neg_mul_neg, one_mul] using
      Submodule.smul_mem _ (-1 : R) (zsmul_mem hbr (Finset.koszulSign (R := ℤ) u j))
  · obtain ⟨i, hi⟩ : ∃ i : Fin (2 * k), α i < truncBound p t_vec i := by
      by_contra hall; push Not at hall; exact hαtop (funext fun i ↦ le_antisymm (hα i) (hall i))
    let β : Fin (2 * k) → ℕ := Function.update α i (α i + 1)
    have hbr := hamiltonianMap_poissonBracket_mem_truncHamiltonian (R := R) (p := p)
      (t_vec := t_vec) (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule
        (isTruncMultiIndex_single hp ht_vec (halfShift i)) ∅)
      (dpGrassmannMonomial_mem_truncDPGrassmannSubmodule (α := β) (fun l ↦ by
        by_cases hli : l = i
        · subst hli; simp only [β, Function.update_self]; omega
        · simp only [β, Function.update_of_ne hli]; exact hα l) u)
    rw [← genVar_inl, poissonBracket_genVar, symplecticConj_inl, halfShift_halfShift,
      specialDeriv_inl_monomial, ite_eq_left (by simp [β]),
      show Function.update β i (β i - 1) = α from funext fun l ↦ by
        by_cases hli : l = i <;> simp [β, hli], map_smul] at hbr
    simpa only [smul_smul, neg_mul_neg, symplecticSign_mul_self, one_smul] using
      Submodule.smul_mem _ (-symplecticSign R (t := t) (Sum.inl i)) hbr

/-- Exact characterization of `truncHamiltonian R t p t_vec`. -/
theorem mem_truncHamiltonian_iff [Fact p.Prime] [CharP R p] (ht_vec : ∀ i, 0 < t_vec i)
    {E : WittSuperalgebra R (2 * k) (2 * t)} :
    E ∈ truncHamiltonian R t p t_vec ↔
      ∃ f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec,
        (dpGrassmannBasis R (2 * k) (2 * t)).repr f (0, ∅) = 0 ∧
        (dpGrassmannBasis R (2 * k) (2 * t)).repr f (truncBound p t_vec, Finset.univ) = 0 ∧
        hamiltonianMap R f = E := by
  let B := dpGrassmannBasis R (2 * k) (2 * t)
  constructor
  · let S : Submodule R (WittSuperalgebra R (2 * k) (2 * t)) :=
      { carrier := {E | ∃ f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec,
          B.repr f (0, ∅) = 0 ∧ B.repr f (truncBound p t_vec, Finset.univ) = 0 ∧
          hamiltonianMap R f = E}
        zero_mem' := ⟨0, Submodule.zero_mem _, by simp, by simp, map_zero _⟩
        add_mem' := fun ⟨f₁, hf₁, h0₁, ht₁, he₁⟩ ⟨f₂, hf₂, h0₂, ht₂, he₂⟩ ↦
          ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, by simp [h0₁, h0₂], by simp [ht₁, ht₂],
            by rw [map_add, he₁, he₂]⟩
        smul_mem' := fun c _ ⟨f, hf, h0, ht, he⟩ ↦
          ⟨c • f, Submodule.smul_mem _ c hf, by simp [h0], by simp [ht], by rw [map_smul, he]⟩ }
    exact fun hE ↦ (truncHamiltonian_le_iff (T := S).mpr fun A ⟨f, hf, hA⟩ B' ⟨g, hg, hB⟩ ↦ by
      subst hA; subst hB; set c := B.repr (poissonBracket R f g) (0, ∅)
      have hsub : ∀ q, B.repr (poissonBracket R f g -
          algebraMap R (DividedPowerGrassmann R (2 * k) (2 * t)) c) q =
          B.repr (poissonBracket R f g) q -
            if (0, (∅ : Finset (Fin (2 * t)))) = q then c else 0 := fun q ↦ by
        rw [map_sub, Finsupp.sub_apply, Algebra.algebraMap_eq_smul_one, map_smul,
          Finsupp.smul_apply, repr_one_eq_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
      refine ⟨poissonBracket R f g - algebraMap R (DividedPowerGrassmann R (2 * k) (2 * t)) c,
        Submodule.sub_mem _ (poissonBracket_mem_truncDPGrassmannSubmodule hf hg) (by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c
            one_mem_truncDPGrassmannSubmodule), by rw [hsub, ite_eq_left rfl, sub_self], ?_,
        by rw [map_sub, hamiltonianMap_algebraMap, sub_zero, wittBracket_hamiltonianMap]⟩
      rw [hsub]; split_ifs with htop
      · rw [← htop, sub_self]
      · rw [repr_poissonBracket_top_eq_zero hf hg, sub_self]) hE
  · rintro ⟨f, hf, _, htop, rfl⟩
    rw [← B.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun ⟨α, u⟩ hmem ↦ ?_
    have hne := Finsupp.mem_support_iff.mp hmem; rw [map_smul, dpGrassmannBasis_apply]
    exact Submodule.smul_mem _ _ (hamiltonianMap_monomial_mem_truncHamiltonian
      (Fact.out : p.Prime).one_lt ht_vec (hf α u hne) fun heq ↦ hne (heq ▸ htop))

/-- Uniqueness of the canonical preimage in `mem_truncHamiltonian_iff`. -/
theorem existsUnique_preimage_of_mem_truncHamiltonian [Fact p.Prime] [CharP R p]
    (ht_vec : ∀ i, 0 < t_vec i) {E : WittSuperalgebra R (2 * k) (2 * t)}
    (hE : E ∈ truncHamiltonian R t p t_vec) :
    ∃! f : DividedPowerGrassmann R (2 * k) (2 * t),
      f ∈ truncDPGrassmannSubmodule R (2 * t) p t_vec ∧
        (dpGrassmannBasis R (2 * k) (2 * t)).repr f (0, ∅) = 0 ∧
        (dpGrassmannBasis R (2 * k) (2 * t)).repr f (truncBound p t_vec, Finset.univ) = 0 ∧
        hamiltonianMap R f = E := by
  obtain ⟨f, hf, h0, htop, rfl⟩ := (mem_truncHamiltonian_iff ht_vec).mp hE
  exact ⟨f, ⟨hf, h0, htop, rfl⟩, fun g ⟨_, hg0, _, hgeq⟩ ↦ sub_eq_zero.mp
    (hamiltonianMap_injective_on_zero_const
      (by rw [map_sub, Finsupp.sub_apply, hg0, h0, sub_self]) (by rw [map_sub, hgeq, sub_self]))⟩
end MonomialBasis

/-- Explicit monomial `R`-basis of the modular Hamiltonian Lie superalgebra `H_R(2k, 2t; t)`. -/
noncomputable def truncHamiltonianBasis (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) [Fact p.Prime] [CharP R p] (ht_vec : ∀ i, 0 < t_vec i) :
    Module.Basis (TruncHamiltonianIndex k t p t_vec) R ↥(truncHamiltonian R t p t_vec) :=
  Module.Basis.mk
    (v := fun idx : TruncHamiltonianIndex k t p t_vec ↦
      ⟨hamiltonianMap R (dpGrassmannMonomial R idx.1.1 idx.1.2),
        hamiltonianMap_monomial_mem_truncHamiltonian (Fact.out : p.Prime).one_lt ht_vec
          idx.2.1 idx.2.2.2⟩)
    (linearIndependent_iff.mpr fun l hl ↦ by
      classical
      let B := dpGrassmannBasis R (2 * k) (2 * t)
      let f := l.sum fun idx r ↦ r • dpGrassmannMonomial R idx.1.1 idx.1.2
      have hrepr : ∀ q, B.repr f q = l.sum fun idx r ↦ if idx.1 = q then r else 0 := fun q ↦ by
        simp only [f, B, Finsupp.sum, map_sum, map_smul, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, dpGrassmannBasis_repr_monomial, Finsupp.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
      have hf0 : f = 0 := hamiltonianMap_injective_on_zero_const
        (by rw [hrepr (0, ∅)]; exact Finset.sum_eq_zero fun idx _ ↦ ite_eq_right idx.2.2.1)
        (by simpa [f, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] using
          congrArg Subtype.val hl)
      ext idx; have hi := hrepr idx.1; rw [hf0, map_zero, Finsupp.zero_apply, Finsupp.sum] at hi
      simp_rw [show ∀ j : TruncHamiltonianIndex k t p t_vec, (j.1 = idx.1) ↔ (j = idx) from
        fun _ ↦ Subtype.ext_iff.symm, Finset.sum_ite_eq'] at hi
      split_ifs at hi with hmem; · exact hi.symm
      · exact Finsupp.notMem_support_iff.mp hmem)
    (fun E _ ↦ by
      let B := dpGrassmannBasis R (2 * k) (2 * t)
      obtain ⟨f, hf, h0, htop, hE⟩ := (mem_truncHamiltonian_iff ht_vec).mp E.2
      rw [show E = ∑ q ∈ (B.repr f).support.attach, B.repr f q.1 •
          ⟨hamiltonianMap R (dpGrassmannMonomial R q.1.1 q.1.2),
            hamiltonianMap_monomial_mem_truncHamiltonian (Fact.out : p.Prime).one_lt ht_vec
              (hf q.1.1 q.1.2 (Finsupp.mem_support_iff.mp q.2))
              (fun heq ↦ Finsupp.mem_support_iff.mp q.2 (by rwa [← Prod.eta q.1, heq]))⟩ from
        Subtype.ext <| by
          conv_lhs => rw [← hE, ← B.linearCombination_repr f, Finsupp.linearCombination_apply,
            Finsupp.sum, map_sum]
          rw [Submodule.coe_sum, ← Finset.sum_attach (B.repr f).support]
          exact Finset.sum_congr rfl fun q _ ↦ by
            simp only [Submodule.coe_smul_of_tower, B, dpGrassmannBasis_apply, map_smul]]
      exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ <|
        have hne := Finsupp.mem_support_iff.mp q.2
        Submodule.subset_span ⟨⟨q.1, hf q.1.1 q.1.2 hne, fun h ↦ hne (h ▸ h0),
          fun h ↦ hne (h ▸ htop)⟩, rfl⟩)
section MonomialBasisAPI
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}
@[grind =] theorem coe_truncHamiltonianBasis [Fact p.Prime] [CharP R p]
    (ht_vec : ∀ i, 0 < t_vec i) (idx : TruncHamiltonianIndex k t p t_vec) :
    (truncHamiltonianBasis R t p t_vec ht_vec idx : WittSuperalgebra R (2 * k) (2 * t)) =
      hamiltonianMap R (dpGrassmannMonomial R idx.1.1 idx.1.2) := by simp [truncHamiltonianBasis]

theorem isHomogeneous_truncHamiltonianBasis [Fact p.Prime] [CharP R p]
    (ht_vec : ∀ i, 0 < t_vec i) (idx : TruncHamiltonianIndex k t p t_vec) :
    truncHamiltonianBasis R t p t_vec ht_vec idx ∈
      subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)
        (idx.1.2.card : ZMod 2) := mem_subGrading_iff.mpr <| by
  rw [coe_truncHamiltonianBasis]
  exact hamiltonianMap_mem_wittGrading (dpGrassmannMonomial_mem_grading idx.1.1 idx.1.2)

/-- Every graded piece `H_r` with `r ≤ |π| + 2t - 3` lies inside `truncHamiltonian`. -/
theorem truncHamiltonianGradedPart_le_truncHamiltonian (hp : 1 < p) (ht_vec : ∀ i, 0 < t_vec i)
    {r : ℤ} (hr_hi : r ≤ ((∑ i, truncBound p t_vec i + 2 * t : ℕ) : ℤ) - 3) :
    truncHamiltonianGradedPart R t p t_vec r ≤ truncHamiltonian R t p t_vec := by
  rw [truncHamiltonianGradedPart_def, Submodule.span_le]; rintro _ ⟨α, u, hα, hdeg, rfl⟩
  refine hamiltonianMap_monomial_mem_truncHamiltonian hp ht_vec hα fun heq ↦ ?_
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp only [Finset.card_univ, Fintype.card_fin] at hdeg
  omega

theorem truncHamiltonianGradedPart_neg_one_le_truncHamiltonian (hp : 1 < p)
    (ht_vec : ∀ i, 0 < t_vec i) (hkt : 0 < k ∨ 0 < t) :
    truncHamiltonianGradedPart R t p t_vec (-1) ≤ truncHamiltonian R t p t_vec :=
  truncHamiltonianGradedPart_le_truncHamiltonian hp ht_vec <| hkt.elim (fun hk ↦ by
    have hsum : ∑ _i : Fin (2 * k), 1 ≤ ∑ i : Fin (2 * k), truncBound p t_vec i :=
      Finset.sum_le_sum fun i _ ↦ by have := truncBound_ge_sub_one p (by omega) ht_vec i; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega) (fun ht ↦ by omega)

theorem truncHamiltonianGradedPart_zero_le_truncHamiltonian (hp : 2 < p) (hk : 0 < k)
    (ht_vec : ∀ i, 0 < t_vec i) :
    truncHamiltonianGradedPart R t p t_vec 0 ≤ truncHamiltonian R t p t_vec :=
  have := sum_truncBound_ge_four hp hk ht_vec
  truncHamiltonianGradedPart_le_truncHamiltonian (by omega) ht_vec (by omega)

theorem hamiltonianMap_genVar_mem_truncHamiltonian (hp : 1 < p) (ht_vec : ∀ i, 0 < t_vec i)
    (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    hamiltonianMap R (genVar R y) ∈ truncHamiltonian R t p t_vec := by
  rcases y with i | j
  · exact truncHamiltonianGradedPart_neg_one_le_truncHamiltonian hp ht_vec
      (Or.inl (by have := i.isLt; omega)) (hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
        (isTruncMultiIndex_single hp ht_vec i) (by simp))
  · exact truncHamiltonianGradedPart_neg_one_le_truncHamiltonian hp ht_vec
      (Or.inr (by have := j.isLt; omega)) (hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
        (isTruncMultiIndex_zero p t_vec) (by simp))

theorem hamiltonianMap_genVar_mul_mem_gradedPart_zero (hp : 2 < p) (ht_vec : ∀ i, 0 < t_vec i)
    (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    hamiltonianMap R (genVar R y * genVar R z) ∈ truncHamiltonianGradedPart R t p t_vec 0 := by
  rcases y with i₁ | j₁ <;> rcases z with i₂ | j₂
  · rw [genVar_inl R (i := i₂), genVar_inl_mul_dpGrassmannMonomial, map_nsmul]
    exact nsmul_mem (hamiltonianMap_monomial_mem_truncHamiltonianGradedPart (fun l ↦ by
      have hl := truncBound_ge_sub_one p (by omega) ht_vec l
      simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega) (by
      simp only [Finset.card_empty, add_zero, Pi.add_apply, Finset.sum_add_distrib,
        Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]; norm_num)) _
  · rw [genVar_inr R (j := j₂), genVar_inl_mul_dpGrassmannMonomial, Pi.zero_apply, zero_add,
      one_smul, zero_add]
    exact hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
      (isTruncMultiIndex_single (by omega) ht_vec i₁) (by simp)
  · rw [genVar_inl R (i := i₂), genVar_inr_mul_dpGrassmannMonomial,
      ite_eq_right (Finset.notMem_empty j₁), Finset.koszulSign_empty, one_smul, Finset.insert_empty]
    exact hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
      (isTruncMultiIndex_single (by omega) ht_vec i₂) (by simp)
  · rw [genVar_inr R (j := j₂), genVar_inr_mul_dpGrassmannMonomial]; split_ifs with hj
    · rw [map_zero]; exact Submodule.zero_mem _
    · rw [map_zsmul]; exact zsmul_mem (hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
        (isTruncMultiIndex_zero p t_vec) (by
          rw [Finset.card_insert_of_notMem hj, Finset.card_singleton]; simp)) _
end MonomialBasisAPI

/-! ### Part 2: Degree `-1` Generators, Quadratic Elements, and Standard Toral Subalgebra -/

/-- The degree-`-1` generator `D_H(x_y)` in `H_R(2k, 2t; t)`. -/
noncomputable def truncHamiltonianGenElem (R : Type*) [CommRing R] {k t p : ℕ}
    (t_vec : Fin (2 * k) → ℕ) (hp : 1 < p) (ht_vec : ∀ i, 0 < t_vec i)
    (y : Fin (2 * k) ⊕ Fin (2 * t)) : ↥(truncHamiltonian R t p t_vec) :=
  ⟨hamiltonianMap R (genVar R y), hamiltonianMap_genVar_mem_truncHamiltonian hp ht_vec y⟩

/-- The quadratic element `D_H(x_y x_z)` in `H_R(2k, 2t; t)`. -/
noncomputable def truncHamiltonianQuadElem (R : Type*) [CommRing R] {k t p : ℕ}
    (t_vec : Fin (2 * k) → ℕ) (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i)
    (y z : Fin (2 * k) ⊕ Fin (2 * t)) : ↥(truncHamiltonian R t p t_vec) :=
  ⟨hamiltonianMap R (genVar R y * genVar R z),
    truncHamiltonianGradedPart_zero_le_truncHamiltonian hp hk ht_vec
      (hamiltonianMap_genVar_mul_mem_gradedPart_zero hp ht_vec y z)⟩

/-- The toral Hamiltonian superderivation `D_H(x_y x_{y'})` in `W_R(2k, 2t)`. -/
noncomputable def toralElem (R : Type*) [CommRing R] {k t : ℕ}
    (y : Fin (2 * k) ⊕ Fin (2 * t)) : WittSuperalgebra R (2 * k) (2 * t) :=
  hamiltonianMap R (genVar R y * genVar R (symplecticConj y))

/-- The toral element `D_H(x_y x_{y'})` inside `H_R(2k, 2t; t)`. -/
noncomputable def toralElemSub (R : Type*) [CommRing R] {k t p : ℕ}
    (t_vec : Fin (2 * k) → ℕ) (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i)
    (y : Fin (2 * k) ⊕ Fin (2 * t)) : ↥(truncHamiltonian R t p t_vec) :=
  truncHamiltonianQuadElem R t_vec hp hk ht_vec y (symplecticConj y)

/-- The standard toral subalgebra `T_H = span_R {D_H(x_y x_{y'}) | y}` of `H_R(2k, 2t; t)`. -/
noncomputable def toralHamiltonianSubmodule (R : Type*) [CommRing R] {k : ℕ} (t p : ℕ)
    (t_vec : Fin (2 * k) → ℕ) (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i) :
    Submodule R ↥(truncHamiltonian R t p t_vec) :=
  Submodule.span R (Set.range (toralElemSub R t_vec hp hk ht_vec))

/-- Toral eigenvalue of `ad (toralElem R y)` on `D_H(x^(α) x^u)`. -/
def toralWeight (R : Type*) [CommRing R] {k t : ℕ} (α : Fin (2 * k) → ℕ)
    (u : Finset (Fin (2 * t))) : Fin (2 * k) ⊕ Fin (2 * t) → R
  | Sum.inl i => symplecticSign R (t := t) (Sum.inl i) * ((α (halfShift i) : R) - (α i : R))
  | Sum.inr j => (if halfShift j ∈ u then (1 : R) else 0) - (if j ∈ u then (1 : R) else 0)

@[simp, grind =] theorem toralWeight_inl (R : Type*) [CommRing R] {k t : ℕ}
    (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))) (i : Fin (2 * k)) :
    toralWeight R α u (Sum.inl i) =
      symplecticSign R (t := t) (Sum.inl i) * ((α (halfShift i) : R) - (α i : R)) := rfl

@[simp, grind =] theorem toralWeight_inr (R : Type*) [CommRing R] {k t : ℕ}
    (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))) (j : Fin (2 * t)) :
    toralWeight R α u (Sum.inr j) =
      (if halfShift j ∈ u then (1 : R) else 0) - (if j ∈ u then (1 : R) else 0) := rfl

section CanonicalElementsAPI
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}

section GenElemAPI
variable (hp : 1 < p) (ht_vec : ∀ i, 0 < t_vec i)
@[simp, grind =] theorem coe_truncHamiltonianGenElem (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    (truncHamiltonianGenElem R t_vec hp ht_vec y : WittSuperalgebra R (2 * k) (2 * t)) =
      hamiltonianMap R (genVar R y) := rfl

theorem isHomogeneous_truncHamiltonianGenElem (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    truncHamiltonianGenElem R t_vec hp ht_vec y ∈
      subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec) (varParity y) :=
  mem_subGrading_iff.mpr (hamiltonianMap_mem_wittGrading (genVar_mem_grading y))

theorem truncHamiltonianGenElem_mem_gradedPart_neg_one (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    truncHamiltonianGenElem R t_vec hp ht_vec y ∈
      truncHamiltonianGradedPartSub R t p t_vec (-1) := by
  change hamiltonianMap R (genVar R y) ∈ truncHamiltonianGradedPart R t p t_vec (-1)
  rw [truncHamiltonianGradedPart_neg_one_eq_span hp ht_vec]; exact Submodule.subset_span ⟨y, rfl⟩

theorem bracket_truncHamiltonianGenElem_truncHamiltonianGenElem [Fact p.Prime] [CharP R p]
    (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (truncHamiltonianGenElem R t_vec hp ht_vec y)
      (truncHamiltonianGenElem R t_vec hp ht_vec z) = 0 := Subtype.ext <| by
  rw [coe_bracket_truncHamiltonian, coe_truncHamiltonianGenElem, coe_truncHamiltonianGenElem,
    wittBracket_hamiltonianMap, poissonBracket_genVar_genVar, Submodule.coe_zero]
  split_ifs <;> simp

theorem truncHamiltonianGradedPartSub_neg_one_eq_span :
    truncHamiltonianGradedPartSub R t p t_vec (-1) =
      Submodule.span R (Set.range (truncHamiltonianGenElem R t_vec hp ht_vec)) := by
  rw [← Submodule.comap_map_eq_of_injective (f := (truncHamiltonian R t p t_vec).subtype)
      Subtype.val_injective (Submodule.span R (Set.range
        (truncHamiltonianGenElem R t_vec hp ht_vec))), Submodule.map_span, ← Set.range_comp]
  change (truncHamiltonianGradedPart R t p t_vec (-1)).comap _ = _
  rw [truncHamiltonianGradedPart_neg_one_eq_span hp ht_vec]; rfl

theorem bracket_genElem_truncHamiltonianBasis [Fact p.Prime] [CharP R p]
    (y : Fin (2 * k) ⊕ Fin (2 * t)) (idx : TruncHamiltonianIndex k t p t_vec) :
    (LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (truncHamiltonianGenElem R t_vec hp ht_vec y)
      (truncHamiltonianBasis R t p t_vec ht_vec idx) : WittSuperalgebra R (2 * k) (2 * t)) =
      (-symplecticSign R (symplecticConj y)) • hamiltonianMap R
        (specialDeriv R (symplecticConj y) (dpGrassmannMonomial R idx.1.1 idx.1.2)) := by
  rw [coe_bracket_truncHamiltonian, coe_truncHamiltonianGenElem, coe_truncHamiltonianBasis,
    wittBracket_genVar_monomial]

/-- Scalar multiples of a degree-`-1` generator `D_H(x_y)` determine their scalar uniquely. -/
theorem eq_of_smul_truncHamiltonianGenElem_eq {c₁ c₂ : R} (y : Fin (2 * k) ⊕ Fin (2 * t))
    (h : c₁ • truncHamiltonianGenElem R t_vec hp ht_vec y =
      c₂ • truncHamiltonianGenElem R t_vec hp ht_vec y) : c₁ = c₂ := by
  have hval := congrFun (congrArg Subtype.val h) (symplecticConj y)
  simp only [Submodule.coe_smul_of_tower, coe_truncHamiltonianGenElem, hamiltonianMap_genVar,
    Pi.smul_apply, Pi.single_eq_same] at hval
  have hcoeff := congrArg (fun f ↦ (dpGrassmannBasis R (2 * k) (2 * t)).repr f (0, ∅)) hval
  simp only [map_smul, Finsupp.smul_apply, repr_one_eq_single, ↓reduceIte, smul_eq_mul,
    mul_one] at hcoeff
  simpa only [mul_assoc, neg_mul_neg, symplecticSign_mul_self, mul_one] using
    congrArg (· * -symplecticSign R (symplecticConj y)) hcoeff
end GenElemAPI

theorem toralElem_def (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElem R y = hamiltonianMap R (genVar R y * genVar R (symplecticConj y)) := rfl

theorem toralElem_symplecticConj (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElem R (symplecticConj y) = koszulSign (varParity y) 1 • toralElem R y := by
  have hdiag : ∀ q : ZMod 2, koszulSign q q = koszulSign q 1 := by decide
  rw [toralElem_def, toralElem_def, symplecticConj_symplecticConj,
    IsSuperCommutative.mul_comm_koszul (genVar_mem_grading (symplecticConj y))
      (genVar_mem_grading y), varParity_symplecticConj, hdiag, map_units_smul]

theorem isHomogeneous_zero_toralElem (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElem R y ∈ wittGrading R (2 * k) (2 * t) 0 := by
  have h0 : varParity y + varParity (symplecticConj y) = 0 := by
    rw [varParity_symplecticConj]; exact (by decide : ∀ q : ZMod 2, q + q = 0) _
  exact hamiltonianMap_mem_wittGrading <|
    h0 ▸ SetLike.mul_mem_graded (genVar_mem_grading y) (genVar_mem_grading (symplecticConj y))

private lemma poissonBracket_toral_genVar (w z : Fin (2 * k) ⊕ Fin (2 * t)) :
    poissonBracket R (genVar R w * genVar R (symplecticConj w)) (genVar R z) =
      (if z = symplecticConj w then symplecticSign R w
       else if z = w then -symplecticSign R w else 0) • genVar R z := by
  rw [poissonBracket_genVar_mul_symplecticConj, specialDeriv_genVar, specialDeriv_genVar]
  by_cases hz1 : z = symplecticConj w
  · subst hz1; simp [(symplecticConj_ne_self w).symm]
  · by_cases hz2 : z = w
    · subst hz2; simp [symplecticConj_ne_self, hz1]
    · simp [hz1, hz2, Ne.symm hz1, Ne.symm hz2]

private lemma poissonBracket_toral_genVar_mul (w y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    poissonBracket R (genVar R w * genVar R (symplecticConj w)) (genVar R y * genVar R z) =
      ((if y = symplecticConj w then symplecticSign R w
        else if y = w then -symplecticSign R w else 0) +
       (if z = symplecticConj w then symplecticSign R w
        else if z = w then -symplecticSign R w else 0)) • (genVar R y * genVar R z) := by
  have h0 : genVar R w * genVar R (symplecticConj w) ∈ dpGrassmannGrading R (2 * k) (2 * t) 0 :=
    (show varParity w + varParity (symplecticConj w) = 0 by
      rw [varParity_symplecticConj]; exact (by decide : ∀ q : ZMod 2, q + q = 0) _) ▸
      SetLike.mul_mem_graded (genVar_mem_grading w) (genVar_mem_grading (symplecticConj w))
  rw [poissonBracket_leibniz h0 (genVar_mem_grading y) (genVar R z), koszulSign_zero_left,
    one_smul, poissonBracket_toral_genVar, poissonBracket_toral_genVar, smul_mul_assoc,
    mul_smul_comm, ← add_smul]

/-- Any two toral elements commute in `W_R(2k, 2t)`: `[toralElem R y, toralElem R z] = 0`. -/
theorem wittBracket_toralElem_toralElem (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    wittBracket R (toralElem R y) (toralElem R z) = 0 := by
  rw [toralElem_def, toralElem_def, wittBracket_hamiltonianMap, poissonBracket_toral_genVar_mul,
    show (if z = symplecticConj y then symplecticSign R y
        else if z = y then -symplecticSign R y else 0) +
      (if symplecticConj z = symplecticConj y then symplecticSign R y
        else if symplecticConj z = y then -symplecticSign R y else 0) = 0 by
      by_cases h1 : z = symplecticConj y
      · subst h1; simp [(symplecticConj_ne_self y).symm]
      · by_cases h2 : z = y
        · subst h2; simp [h1]
        · have h3 : symplecticConj z ≠ symplecticConj y := fun h ↦
            h2 (symplecticConj_injective k t h)
          have h4 : symplecticConj z ≠ y := fun h ↦ h1 (by rw [← h, symplecticConj_symplecticConj])
          simp [h1, h2, h3, h4], zero_smul, map_zero]

private lemma genVar_inl_mul_specialDeriv_monomial (i : Fin (2 * k))
    (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))) :
    genVar R (Sum.inl i) * specialDeriv R (Sum.inl i) (dpGrassmannMonomial R α u) =
      (α i : R) • dpGrassmannMonomial R α u := by
  rw [specialDeriv_inl_monomial]; split_ifs with hpos
  · rw [genVar_inl_mul_dpGrassmannMonomial, Function.update_self, Nat.sub_add_cancel hpos,
      Nat.cast_smul_eq_nsmul]
    congr 2; ext l; by_cases hli : l = i
    · subst hli; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
    · simp [Function.update_of_ne hli, Pi.single_eq_of_ne hli]
  · simp [show α i = 0 by omega]

private lemma genVar_inr_mul_specialDeriv_monomial (j : Fin (2 * t))
    (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))) :
    genVar R (Sum.inr j) * specialDeriv R (Sum.inr j) (dpGrassmannMonomial R α u) =
      (if j ∈ u then (1 : R) else 0) • dpGrassmannMonomial R α u := by
  rw [specialDeriv_inr_monomial]; split_ifs with hju
  · rw [mul_smul_comm, genVar_inr_mul_dpGrassmannMonomial,
      ite_eq_right (Finset.notMem_erase j u), Finset.insert_erase hju,
      show Finset.koszulSign (R := ℤ) u j = Finset.koszulSign (R := ℤ) (u.erase j) j by
        conv_lhs => rw [← Finset.insert_erase hju]
        exact Finset.koszulSign_insert_self _ _, ← mul_smul, Finset.koszulSign_mul_self,
      one_smul, one_smul]
  · simp

/-- Exact toral eigenvalue formula on monomials `D_H(x^(α) x^u)`. -/
theorem wittBracket_toralElem_monomial (y : Fin (2 * k) ⊕ Fin (2 * t))
    (α : Fin (2 * k) → ℕ) (u : Finset (Fin (2 * t))) :
    wittBracket R (toralElem R y) (hamiltonianMap R (dpGrassmannMonomial R α u)) =
      toralWeight R α u y • hamiltonianMap R (dpGrassmannMonomial R α u) := by
  rw [toralElem_def, wittBracket_hamiltonianMap, poissonBracket_genVar_mul_symplecticConj,
    map_smul, map_sub]
  rcases y with i | j
  · simp only [symplecticConj_inl, genVar_inl_mul_specialDeriv_monomial, map_smul, ← sub_smul,
      smul_smul, toralWeight]
  · simp only [symplecticConj_inr, symplecticSign_inr, one_smul,
      genVar_inr_mul_specialDeriv_monomial, map_smul, ← sub_smul, toralWeight]
section ToralSubAPI
variable (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i)
@[simp, grind =] theorem coe_truncHamiltonianQuadElem (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    (truncHamiltonianQuadElem R t_vec hp hk ht_vec y z : WittSuperalgebra R (2 * k) (2 * t)) =
      hamiltonianMap R (genVar R y * genVar R z) := rfl

theorem isHomogeneous_truncHamiltonianQuadElem (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    truncHamiltonianQuadElem R t_vec hp hk ht_vec y z ∈
      subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)
        (varParity y + varParity z) := mem_subGrading_iff.mpr <| hamiltonianMap_mem_wittGrading <|
  SetLike.mul_mem_graded (genVar_mem_grading y) (genVar_mem_grading z)

theorem truncHamiltonianQuadElem_mem_gradedPart_zero (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    truncHamiltonianQuadElem R t_vec hp hk ht_vec y z ∈
      truncHamiltonianGradedPartSub R t p t_vec 0 :=
  hamiltonianMap_genVar_mul_mem_gradedPart_zero hp ht_vec y z

@[simp, grind =] theorem coe_toralElemSub (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    (toralElemSub R t_vec hp hk ht_vec y : WittSuperalgebra R (2 * k) (2 * t)) = toralElem R y :=
  rfl

theorem toralElemSub_symplecticConj (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElemSub R t_vec hp hk ht_vec (symplecticConj y) =
      koszulSign (varParity y) 1 • toralElemSub R t_vec hp hk ht_vec y := Subtype.ext <| by
  rw [coe_toralElemSub, toralElem_symplecticConj]
  rcases Int.units_eq_one_or (koszulSign (varParity y) 1) with h | h <;> simp [h]

theorem isHomogeneous_zero_toralElemSub (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElemSub R t_vec hp hk ht_vec y ∈
      subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec) 0 :=
  mem_subGrading_iff.mpr (isHomogeneous_zero_toralElem y)

theorem toralElemSub_mem_gradedPart_zero (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElemSub R t_vec hp hk ht_vec y ∈ truncHamiltonianGradedPartSub R t p t_vec 0 :=
  truncHamiltonianQuadElem_mem_gradedPart_zero hp hk ht_vec y (symplecticConj y)

theorem toralHamiltonianSubmodule_def :
    toralHamiltonianSubmodule R t p t_vec hp hk ht_vec =
      Submodule.span R (Set.range (toralElemSub R t_vec hp hk ht_vec)) := rfl

theorem toralElemSub_mem_toralHamiltonianSubmodule (y : Fin (2 * k) ⊕ Fin (2 * t)) :
    toralElemSub R t_vec hp hk ht_vec y ∈ toralHamiltonianSubmodule R t p t_vec hp hk ht_vec :=
  Submodule.subset_span ⟨y, rfl⟩
end ToralSubAPI
section ToralBrackets
variable [Fact p.Prime] [CharP R p] (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i)
theorem bracket_toralElemSub_toralElemSub (y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec y) (toralElemSub R t_vec hp hk ht_vec z) = 0 :=
  Subtype.ext (by rw [coe_bracket_truncHamiltonian, coe_toralElemSub, coe_toralElemSub,
    Submodule.coe_zero, wittBracket_toralElem_toralElem])

/-- The standard toral subalgebra `T_H` is an abelian subalgebra of `H_R(2k, 2t; t)`. -/
theorem isAbelianSubalgebra_toralHamiltonianSubmodule :
    IsAbelianSubalgebra
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralHamiltonianSubmodule R t p t_vec hp hk ht_vec) :=
  isAbelianSubalgebra_span_range _ _ (bracket_toralElemSub_toralElemSub hp hk ht_vec)

theorem bracket_toralElemSub_truncHamiltonianBasis (y : Fin (2 * k) ⊕ Fin (2 * t))
    (idx : TruncHamiltonianIndex k t p t_vec) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec y) (truncHamiltonianBasis R t p t_vec ht_vec idx) =
      toralWeight R idx.1.1 idx.1.2 y • truncHamiltonianBasis R t p t_vec ht_vec idx :=
  Subtype.ext (by rw [coe_bracket_truncHamiltonian, coe_toralElemSub, Submodule.coe_smul_of_tower,
    coe_truncHamiltonianBasis, wittBracket_toralElem_monomial])

private lemma bracket_toralElemSub_genElem (w z : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec w) (truncHamiltonianGenElem R t_vec (by omega) ht_vec z) =
      (if z = symplecticConj w then symplecticSign R w
       else if z = w then -symplecticSign R w else 0) •
        truncHamiltonianGenElem R t_vec (by omega) ht_vec z := Subtype.ext (by
  rw [coe_bracket_truncHamiltonian, coe_toralElemSub, coe_truncHamiltonianGenElem,
    Submodule.coe_smul_of_tower, coe_truncHamiltonianGenElem, toralElem_def,
    wittBracket_hamiltonianMap, poissonBracket_toral_genVar, map_smul])

theorem bracket_toralElemSub_genElem_self (w : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec w) (truncHamiltonianGenElem R t_vec (by omega) ht_vec w) =
      (-symplecticSign R w) • truncHamiltonianGenElem R t_vec (by omega) ht_vec w := by
  rw [bracket_toralElemSub_genElem, ite_eq_right (symplecticConj_ne_self w).symm, ite_eq_left rfl]

theorem bracket_toralElemSub_genElem_symplecticConj (w : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec w)
      (truncHamiltonianGenElem R t_vec (by omega) ht_vec (symplecticConj w)) =
      symplecticSign R w •
        truncHamiltonianGenElem R t_vec (by omega) ht_vec (symplecticConj w) := by
  rw [bracket_toralElemSub_genElem, ite_eq_left rfl]

theorem bracket_toralElemSub_genElem_of_ne {w z : Fin (2 * k) ⊕ Fin (2 * t)}
    (h1 : z ≠ w) (h2 : z ≠ symplecticConj w) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec w)
      (truncHamiltonianGenElem R t_vec (by omega) ht_vec z) = 0 := by
  rw [bracket_toralElemSub_genElem, ite_eq_right h2, ite_eq_right h1, zero_smul]

/-- Toral action on a general quadratic element `D_H(x_y x_z)`. -/
theorem bracket_toralElemSub_quadElem (w y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (toralElemSub R t_vec hp hk ht_vec w) (truncHamiltonianQuadElem R t_vec hp hk ht_vec y z) =
      ((if y = symplecticConj w then symplecticSign R w
        else if y = w then -symplecticSign R w else 0) +
       (if z = symplecticConj w then symplecticSign R w
        else if z = w then -symplecticSign R w else 0)) •
        truncHamiltonianQuadElem R t_vec hp hk ht_vec y z := Subtype.ext (by
  rw [coe_bracket_truncHamiltonian, coe_toralElemSub, coe_truncHamiltonianQuadElem,
    Submodule.coe_smul_of_tower, coe_truncHamiltonianQuadElem, toralElem_def,
    wittBracket_hamiltonianMap, poissonBracket_toral_genVar_mul, map_smul])

/-- Bracket of a degree-`-1` generator `D_H(x_w)` with a quadratic element `D_H(x_y x_z)`. -/
theorem bracket_genElem_quadElem (w y z : Fin (2 * k) ⊕ Fin (2 * t)) :
    LieSuperalgebra.bracket
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (truncHamiltonianGenElem R t_vec (by omega) ht_vec w)
      (truncHamiltonianQuadElem R t_vec hp hk ht_vec y z) =
      (-symplecticSign R (symplecticConj w)) •
        ((if y = symplecticConj w then (1 : R) else 0) •
            truncHamiltonianGenElem R t_vec (by omega) ht_vec z +
          (koszulSign (varParity w) (varParity y) •
            (if z = symplecticConj w then (1 : R) else 0)) •
            truncHamiltonianGenElem R t_vec (by omega) ht_vec y) := Subtype.ext <| by
  rw [coe_bracket_truncHamiltonian, coe_truncHamiltonianGenElem, coe_truncHamiltonianQuadElem,
    wittBracket_hamiltonianMap, poissonBracket_genVar,
    (isSuperderivation_specialDeriv R (symplecticConj w)).leibniz (genVar_mem_grading y)
      (genVar R z), specialDeriv_genVar, specialDeriv_genVar, varParity_symplecticConj,
    map_smul, map_add, map_units_smul, Submodule.coe_smul_of_tower, Submodule.coe_add,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, coe_truncHamiltonianGenElem,
    coe_truncHamiltonianGenElem]
  congr 1; congr 1
  · by_cases hy : y = symplecticConj w
    · simp [hy]
    · simp [hy, Ne.symm hy]
  · by_cases hz : z = symplecticConj w
    · rcases Int.units_eq_one_or (koszulSign (varParity w) (varParity y)) with h | h <;>
        simp [hz, h]
    · simp [hz, Ne.symm hz]
end ToralBrackets
end CanonicalElementsAPI

/-! ### Part 3: Structure Theorems of `H_R(2k, 2t; t)` -/
section StructureTheorems
variable {R : Type*} [CommRing R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ} [Fact p.Prime] [CharP R p]
/-- The degree-`(-1)` component `H_{-1}` is an abelian subalgebra of `H_R(2k, 2t; t)`. -/
theorem isAbelianSubalgebra_truncHamiltonianGradedPartSub_neg_one (ht_vec : ∀ i, 0 < t_vec i) :
    IsAbelianSubalgebra
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (truncHamiltonianGradedPartSub R t p t_vec (-1)) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [truncHamiltonianGradedPartSub_neg_one_eq_span hp1 ht_vec]
  exact isAbelianSubalgebra_span_range _ _
    (bracket_truncHamiltonianGenElem_truncHamiltonianGenElem hp1 ht_vec)

/-- `x ∈ H_{-1}` if and only if `x` supercommutes with every degree-`-1` generator `D_H(x_y)`. -/
theorem mem_truncHamiltonianGradedPartSub_neg_one_iff (ht_vec : ∀ i, 0 < t_vec i)
    (x : ↥(truncHamiltonian R t p t_vec)) :
    x ∈ truncHamiltonianGradedPartSub R t p t_vec (-1) ↔
      ∀ y : Fin (2 * k) ⊕ Fin (2 * t),
        LieSuperalgebra.bracket
          (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
          (truncHamiltonianGenElem R t_vec (Fact.out : p.Prime).one_lt ht_vec y) x = 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt; let B := dpGrassmannBasis R (2 * k) (2 * t)
  refine ⟨fun hx y ↦ isAbelianSubalgebra_truncHamiltonianGradedPartSub_neg_one ht_vec _
    (truncHamiltonianGenElem_mem_gradedPart_neg_one hp1 ht_vec y) _ hx, fun hcomm ↦ ?_⟩
  obtain ⟨f, hf, h0, _, hfE⟩ := (mem_truncHamiltonian_iff ht_vec).mp x.2
  have hderiv : ∀ z, ∃ c : R, specialDeriv R z f = algebraMap R _ c := fun z ↦ by
    apply hamiltonianMap_eq_zero_iff.mp
    have hz := congrArg Subtype.val (hcomm (symplecticConj z))
    rw [coe_bracket_truncHamiltonian, coe_truncHamiltonianGenElem, ← hfE,
      wittBracket_hamiltonianMap, poissonBracket_genVar, symplecticConj_symplecticConj,
      map_smul, Submodule.coe_zero] at hz
    simpa only [smul_smul, neg_mul_neg, symplecticSign_mul_self, one_smul, smul_zero] using
      congrArg (fun E ↦ (-symplecticSign R z) • E) hz
  have hrepr_alg : ∀ (c : R) (q : (Fin (2 * k) → ℕ) × Finset (Fin (2 * t))),
      ((0 : Fin (2 * k) → ℕ), (∅ : Finset (Fin (2 * t)))) ≠ q →
      B.repr (algebraMap R (DividedPowerGrassmann R (2 * k) (2 * t)) c) q = 0 := fun c q hq ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, repr_one_eq_single,
      ite_eq_right hq, smul_zero]
  have hdeg : ∀ α u, B.repr f (α, u) ≠ 0 → ∑ i, α i + u.card = 1 := fun α u hne ↦ by
    have hge1 : 1 ≤ ∑ i, α i + u.card := by
      by_contra hlt
      exact hne (by rwa [show α = 0 from funext fun i ↦ Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega),
        Finset.card_eq_zero.mp (by omega : u.card = 0)])
    by_contra hne1; have hge2 : 2 ≤ ∑ i, α i + u.card := by omega
    by_cases hα0 : α = 0
    · subst hα0; simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at hge2
      obtain ⟨j, hju⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
      obtain ⟨c, hc⟩ := hderiv (Sum.inr j)
      have hr := repr_specialDeriv_inr j f 0 (Finset.notMem_erase j u)
      rw [Finset.insert_erase hju, hc, hrepr_alg c _ fun heq ↦ by
        have := congrArg Finset.card (Prod.mk.inj heq).2
        rw [Finset.card_empty, Finset.card_erase_of_mem hju] at this; omega] at hr
      exact hne <| by
        simpa only [smul_smul, Finset.koszulSign_mul_self, one_smul, smul_zero] using
          congrArg (fun r : R ↦ Finset.koszulSign (R := ℤ) (u.erase j) j • r) hr.symm
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα0; rw [Pi.zero_apply] at hi
      set β := Function.update α i (α i - 1)
      have hsumβ : ∑ l, β l + u.card = ∑ l, α l + u.card - 1 := by
        have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
        rw [show β i = α i - 1 from Function.update_self i _ α, Finset.sum_congr rfl fun l hl ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _] at h1; omega
      obtain ⟨c, hc⟩ := hderiv (Sum.inl i); have hr := repr_specialDeriv_inl i f β u
      rw [show Function.update β i (β i + 1) = α from funext fun l ↦ by
            by_cases hli : l = i
            · subst hli; simp only [β, Function.update_self]; omega
            · simp [β, Function.update_of_ne hli],
          hc, hrepr_alg c _ fun heq ↦ by
            rcases Prod.mk.inj heq with ⟨hβ0, hu0⟩
            have : ∑ l, β l + u.card = 0 := by rw [← hβ0, ← hu0]; simp
            omega] at hr; exact hne hr.symm
  change x.val ∈ truncHamiltonianGradedPart R t p t_vec (-1)
  rw [← hfE, ← B.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨α, u⟩ hp ↦ ?_
  rw [map_smul, dpGrassmannBasis_apply]; have hne := Finsupp.mem_support_iff.mp hp
  refine Submodule.smul_mem _ _ (hamiltonianMap_monomial_mem_truncHamiltonianGradedPart
    (hf α u hne) ?_); dsimp only; have := hdeg α u hne; omega

/-- Centralizer of `H_{-1}` in `H_R(2k, 2t; t)` equals `H_{-1}`: `Z_H(H_{-1}) = H_{-1}`. -/
theorem centralizer_truncHamiltonianGradedPartSub_neg_one (ht_vec : ∀ i, 0 < t_vec i) :
    centralizerSubmodule
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (truncHamiltonianGradedPartSub R t p t_vec (-1) : Set ↥(truncHamiltonian R t p t_vec)) =
      truncHamiltonianGradedPartSub R t p t_vec (-1) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let ℒ := subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)
  refine le_antisymm (fun x hx ↦ (mem_truncHamiltonianGradedPartSub_neg_one_iff ht_vec x).mpr
    fun y ↦ ?_) (isAbelianSubalgebra_truncHamiltonianGradedPartSub_neg_one ht_vec)
  have hy := isHomogeneous_truncHamiltonianGenElem (R := R) hp1 ht_vec y
  have hpart : ∀ d : ZMod 2, LieSuperalgebra.bracket ℒ
      (truncHamiltonianGenElem R t_vec hp1 ht_vec y) (proj ℒ d x) = 0 := fun d ↦ by
    have hproj := congrArg (proj ℒ (d + varParity y)) (show
      LieSuperalgebra.bracket ℒ (proj ℒ 0 x) (truncHamiltonianGenElem R t_vec hp1 ht_vec y) +
      LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (truncHamiltonianGenElem R t_vec hp1 ht_vec y) = 0 by
        rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one,
          hx _ (truncHamiltonianGenElem_mem_gradedPart_neg_one hp1 ht_vec y)])
    rw [map_add, map_zero] at hproj
    have h0 := LieSuperalgebra.bracket_mem_grading (ℒ := ℒ) (proj_mem ℒ 0 x) hy
    have h1 := LieSuperalgebra.bracket_mem_grading (ℒ := ℒ) (proj_mem ℒ 1 x) hy
    refine (LieSuperalgebra.bracket_eq_zero_comm_of_mem ℒ hy (proj_mem ℒ d x)).mpr ?_
    rcases eq_zero_or_eq_one d with rfl | rfl
    · rwa [proj_of_mem_same ℒ h0, proj_of_mem_ne ℒ h1 ((by decide : ∀ q : ZMod 2, 1 + q ≠ 0 + q) _),
        add_zero] at hproj
    · rwa [proj_of_mem_ne ℒ h0 ((by decide : ∀ q : ZMod 2, 0 + q ≠ 1 + q) _), proj_of_mem_same ℒ h1,
        zero_add] at hproj
  rw [← proj_zero_add_proj_one ℒ x, map_add, hpart 0, hpart 1, add_zero]
section DerivedAndCenter
variable (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i)
include hp hk ht_vec
/-- Perfectness of the modular Hamiltonian Lie superalgebra: `[H, H] = H`. -/
theorem derived_truncHamiltonian_eq_top :
    derivedSubmodule
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)) = ⊤ := by
  let ℒ := subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)
  rw [eq_top_iff, ← (truncHamiltonianBasis R t p t_vec ht_vec).span_eq, Submodule.span_le]
  rintro _ ⟨idx, rfl⟩; simp only [SetLike.mem_coe]
  have hα := idx.2.1; have hnetop := idx.2.2.2
  by_cases hαtop : idx.1.1 = truncBound p t_vec
  · obtain ⟨j, hj⟩ : ∃ j : Fin (2 * t), j ∉ idx.1.2 := by
      by_contra hall; push Not at hall
      exact hnetop (Prod.ext hαtop (Finset.eq_univ_iff_forall.mpr hall))
    by_cases hins : insert j idx.1.2 = Finset.univ
    · have hmem' : halfShift j ∈ idx.1.2 :=
        (Finset.mem_insert.mp (hins.symm ▸ Finset.mem_univ _)).resolve_left (halfShift_ne_self j)
      have hbr := bracket_toralElemSub_truncHamiltonianBasis (R := R) hp hk ht_vec (Sum.inr j) idx ▸
        bracket_mem_derivedSubmodule ℒ (toralElemSub R t_vec hp hk ht_vec (Sum.inr j))
          (truncHamiltonianBasis R t p t_vec ht_vec idx)
      simpa [toralWeight, hmem', hj] using hbr
    · let idx' : TruncHamiltonianIndex k t p t_vec := ⟨(idx.1.1, insert j idx.1.2), hα,
        fun h ↦ Finset.insert_ne_empty j idx.1.2 (Prod.mk.inj h).2, fun h ↦ hins (Prod.mk.inj h).2⟩
      have hbr : -(Finset.koszulSign (R := ℤ) idx.1.2 j •
          truncHamiltonianBasis R t p t_vec ht_vec idx) ∈ derivedSubmodule ℒ := by
        convert bracket_mem_derivedSubmodule ℒ
          (truncHamiltonianGenElem R t_vec (by omega) ht_vec (Sum.inr (halfShift j)))
          (truncHamiltonianBasis R t p t_vec ht_vec idx') using 1
        refine Subtype.ext (by
          rw [bracket_genElem_truncHamiltonianBasis, symplecticConj_inr, halfShift_halfShift,
            symplecticSign_inr, Submodule.coe_neg, Submodule.coe_smul_of_tower,
            coe_truncHamiltonianBasis]
          change _ = (-1 : R) • hamiltonianMap R (specialDeriv R (Sum.inr j)
              (dpGrassmannMonomial R idx.1.1 (insert j idx.1.2)))
          rw [specialDeriv_inr_monomial, ite_eq_left (Finset.mem_insert_self j idx.1.2),
            Finset.erase_insert hj, Finset.koszulSign_insert_self, map_zsmul, neg_smul, one_smul])
      simpa only [smul_neg, neg_neg, ← mul_smul, Finset.koszulSign_mul_self, one_smul] using
        neg_mem (zsmul_mem hbr (Finset.koszulSign (R := ℤ) idx.1.2 j))
  · obtain ⟨i, hi⟩ : ∃ i : Fin (2 * k), idx.1.1 i < truncBound p t_vec i := by
      by_contra hall; push Not at hall; exact hαtop (funext fun i ↦ le_antisymm (hα i) (hall i))
    let β := Function.update idx.1.1 i (idx.1.1 i + 1)
    by_cases hβtop : (β, idx.1.2) = (truncBound p t_vec, Finset.univ)
    · have hβeq : β = truncBound p t_vec := (Prod.mk.inj hβtop).1
      have hcast : ∀ (l : Fin (2 * k)) (a b : ℕ), a + b = p ^ t_vec l → (a : R) + (b : R) = 0 := by
        intro l a b hab; rw [← Nat.cast_add, hab, CharP.cast_eq_zero_iff R p _]
        exact dvd_pow_self p (by have := ht_vec l; omega)
      have hdiff : (idx.1.1 (halfShift i) : R) - (idx.1.1 i : R) = 1 := by
        have h1 : (idx.1.1 (halfShift i) : R) + (1 : ℕ) = 0 := hcast (halfShift i) _ 1 (by
          have h := congrFun hβeq (halfShift i); simp only [β,
            Function.update_of_ne (halfShift_ne_self i), truncBound_def] at h
          have := Nat.one_le_pow (t_vec (halfShift i)) p (by omega); omega)
        have h2 : (idx.1.1 i : R) + (2 : ℕ) = 0 := hcast i _ 2 (by
          have h := congrFun hβeq i; simp only [β, Function.update_self, truncBound_def] at h
          have := Nat.one_le_pow (t_vec i) p (by omega); omega)
        push_cast at h1 h2; rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]; ring
      have hbr := bracket_toralElemSub_truncHamiltonianBasis (R := R) hp hk ht_vec (Sum.inl i) idx ▸
        bracket_mem_derivedSubmodule ℒ (toralElemSub R t_vec hp hk ht_vec (Sum.inl i))
          (truncHamiltonianBasis R t p t_vec ht_vec idx)
      rw [toralWeight, hdiff, mul_one] at hbr
      simpa only [smul_smul, symplecticSign_mul_self, one_smul] using
        Submodule.smul_mem _ (symplecticSign R (t := t) (Sum.inl i)) hbr
    · let idx' : TruncHamiltonianIndex k t p t_vec := ⟨(β, idx.1.2), fun l ↦ by
          by_cases hli : l = i
          · subst hli; simp only [β, Function.update_self]; omega
          · simp only [β, Function.update_of_ne hli]; exact hα l,
        fun h ↦ by have := congrFun (Prod.mk.inj h).1 i; simp [β] at this, hβtop⟩
      have hbr : (-symplecticSign R (t := t) (Sum.inl i)) •
          truncHamiltonianBasis R t p t_vec ht_vec idx ∈ derivedSubmodule ℒ := by
        convert bracket_mem_derivedSubmodule ℒ
          (truncHamiltonianGenElem R t_vec (by omega) ht_vec (Sum.inl (halfShift i)))
          (truncHamiltonianBasis R t p t_vec ht_vec idx') using 1
        refine Subtype.ext (by
          rw [bracket_genElem_truncHamiltonianBasis, symplecticConj_inl, halfShift_halfShift,
            Submodule.coe_smul_of_tower, coe_truncHamiltonianBasis]
          change _ = (-symplecticSign R (t := t) (Sum.inl i)) •
            hamiltonianMap R (specialDeriv R (Sum.inl i) (dpGrassmannMonomial R β idx.1.2))
          rw [specialDeriv_inl_monomial, ite_eq_left (by simp [β]),
            show Function.update β i (β i - 1) = idx.1.1 from funext fun l ↦ by
              by_cases hli : l = i <;> simp [β, hli]])
      simpa only [smul_smul, neg_mul_neg, symplecticSign_mul_self, one_smul] using
        Submodule.smul_mem _ (-symplecticSign R (t := t) (Sum.inl i)) hbr

/-- The modular Hamiltonian Lie superalgebra has trivial center: `Z(H) = 0`. -/
theorem center_truncHamiltonian_eq_bot :
    centerSubmodule
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)) = ⊥ := by
  let ℒ := subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)
  rw [Submodule.eq_bot_iff]; intro x hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp <| by
    rw [← truncHamiltonianGradedPartSub_neg_one_eq_span (by omega : 1 < p) ht_vec,
      ← centralizer_truncHamiltonianGradedPartSub_neg_one (R := R) ht_vec]
    exact fun z _ ↦ (mem_centerSubmodule_iff ℒ).mp hx z
  suffices hc : ∀ w, c w = 0 by simp [hc]
  intro w
  have hval := congrFun (congrArg Subtype.val (show ∑ y, LieSuperalgebra.bracket ℒ
      (toralElemSub R t_vec hp hk ht_vec w)
      (c y • truncHamiltonianGenElem R t_vec (by omega) ht_vec y) = 0 by
    rw [← map_sum, bracket_skew_of_mem_zero_left ℒ (isHomogeneous_zero_toralElemSub hp hk ht_vec w),
      (mem_centerSubmodule_iff ℒ).mp hx, neg_zero])) (symplecticConj w)
  rw [Submodule.coe_zero, Pi.zero_apply, Submodule.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single w (fun y _ hyw ↦ by
      rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply]
      by_cases hyw' : y = symplecticConj w
      · subst hyw'; rw [bracket_toralElemSub_genElem_symplecticConj hp hk ht_vec w,
          Submodule.coe_smul_of_tower, coe_truncHamiltonianGenElem, hamiltonianMap_genVar,
          symplecticConj_symplecticConj, Pi.smul_apply,
          Pi.single_eq_of_ne (symplecticConj_ne_self w), smul_zero, smul_zero]
      · rw [bracket_toralElemSub_genElem_of_ne hp hk ht_vec hyw hyw', Submodule.coe_zero,
          Pi.zero_apply, smul_zero]) (fun h ↦ absurd (Finset.mem_univ w) h),
    map_smul, bracket_toralElemSub_genElem_self hp hk ht_vec w, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, coe_truncHamiltonianGenElem, hamiltonianMap_genVar,
    Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same] at hval
  have hcoeff := congrArg (fun f ↦ (dpGrassmannBasis R (2 * k) (2 * t)).repr f (0, ∅)) hval
  simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, repr_one_eq_single,
    ↓reduceIte, smul_eq_mul, mul_one] at hcoeff
  let a := symplecticSign R w; let b := symplecticSign R (symplecticConj w)
  calc c w = c w * ((a * a) * (b * b)) := by simp [a, b]
    _ = (-a) * (-b) * (c w * (-a * -b)) := by ring
    _ = (-a) * (-b) * 0 := congrArg (fun r : R ↦ (-a) * (-b) * r) hcoeff
    _ = 0 := mul_zero _

/-- The centralizer of the derived subalgebra `[H, H]` in `H_R(2k, 2t; t)` vanishes. -/
theorem centralizer_derived_truncHamiltonian_eq_bot :
    centralizerSubmodule
      (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec))
      (derivedSubmodule
        (subGrading (wittGrading R (2 * k) (2 * t)) (truncHamiltonian R t p t_vec)) :
        Set ↥(truncHamiltonian R t p t_vec)) = ⊥ := by
  rw [centralizerSubmodule_derivedSubmodule_eq_centerSubmodule _
      (derived_truncHamiltonian_eq_top hp hk ht_vec),
    center_truncHamiltonian_eq_bot hp hk ht_vec]
end DerivedAndCenter
end StructureTheorems

/-! ### Non-Vacuity Witnesses -/
section Witnesses
variable {R : Type*} [CommRing R] [Nontrivial R] {k t p : ℕ} {t_vec : Fin (2 * k) → ℕ}
/-- Over any nontrivial commutative ring `R`, every degree-`-1` generator is nonzero. -/
theorem truncHamiltonianGenElem_ne_zero (hp : 1 < p) (ht_vec : ∀ i, 0 < t_vec i)
    (y : Fin (2 * k) ⊕ Fin (2 * t)) : truncHamiltonianGenElem R t_vec hp ht_vec y ≠ 0 :=
  fun h ↦ hamiltonianMap_genVar_ne_zero y (congrArg Subtype.val h)

/-- Over any nontrivial commutative ring `R`, every toral element is nonzero. -/
theorem toralElemSub_ne_zero (hp : 2 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i)
    (y : Fin (2 * k) ⊕ Fin (2 * t)) : toralElemSub R t_vec hp hk ht_vec y ≠ 0 := fun h ↦ by
  have hy := congrFun (congrArg Subtype.val h) y
  rw [coe_toralElemSub, toralElem_def, hamiltonianMap_genVar_mul_symplecticConj,
    Submodule.coe_zero, Pi.zero_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.single_eq_of_ne (symplecticConj_ne_self y).symm, Pi.single_eq_same, zero_sub,
    smul_neg] at hy
  exact genVar_ne_zero y <| by
    simpa only [smul_smul, symplecticSign_mul_self, one_smul, smul_zero] using
      congrArg (fun f ↦ symplecticSign R y • f) (neg_eq_zero.mp hy)

/-- Over any nontrivial commutative ring `R`, `H_R(2k, 2t; t)` is nontrivial when `k > 0`. -/
theorem nontrivial_truncHamiltonian (hp : 1 < p) (hk : 0 < k) (ht_vec : ∀ i, 0 < t_vec i) :
    Nontrivial ↥(truncHamiltonian R t p t_vec) :=
  ⟨truncHamiltonianGenElem R t_vec hp ht_vec (Sum.inl ⟨0, by omega⟩), 0,
    truncHamiltonianGenElem_ne_zero hp ht_vec _⟩
end Witnesses

end
end LieSuperalgebra
