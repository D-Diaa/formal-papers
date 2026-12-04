module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import PaperLib.RepresentationTheory.RealReductive.CharacterLocalL1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harish-Chandra Discrete Series and the Elliptic Weyl Formula on $U(p, q)$

This module develops Harish-Chandra's elliptic Weyl character formula, $L$-packet stability,
and uniqueness from regular compact-torus restriction for the discrete series of the
indefinite unitary group $U(p, q)$ along the compact Cartan subgroup
$T \subset U(p) \times U(q) \subset U(p, q)$ (Harish-Chandra, *Acta Math.* 113 (1965),
Theorem 2, and *Acta Math.* 116 (1966), Theorem 16, together with A. W. Knapp,
*Representation Theory of Semisimple Groups*, Theorem 12.7).

1. **Compact Cartan Weyl embedding and $L$-packet coset geometry**:
   `compactWeylPerm` and `compactWeylHom` embed $W_K \simeq \mathfrak{S}_p \times \mathfrak{S}_q$
   into $W_G \simeq \mathfrak{S}_{p+q}$ as `compactWeylSubgroup` of index `lPacketCard`,
   with `noncompactSwap`, `IsRegularWeight`, `IsDominantWeight`, `IsCompactDominant`, `packetSign`.
2. **Elliptic Weyl numerators, Vandermonde denominator, and discrete-series characters**:
   From `torusMonomial`, we construct `fullWeylNum`, `compactWeylNum`, `ellipticWeylDen`,
   `sumWeylDen`, and the guarded character `discreteSeriesChar` on $T_{\mathrm{reg}}$.
3. **Exact $L$-packet cancellation and $W_G$-stability**:
   `sum_signed_compactWeylNum` and `norm_sum_compactWeylNum` show `lPacketCharSum` equals the
   full Weyl ratio and is completely $W_G$-invariant (`lPacketCharSum_weyl_inv`).
4. **Regular-torus uniqueness and compact $U(n)$ Weyl dimension limit**:
   `weylOrbitCombo_unique_on_reg` and `orbitExpansion_unique_on_reg` prove $T_{\mathrm{reg}}$
   uniqueness, while `fullWeylNum_pow_comm`, `fullWeylNum_weylRho_eq_den`, `compactUnitaryChar`,
   `weylDim`, and `tendsto_compactUnitaryChar_id` give the analytic identity limit.
5. **Concrete ground realizations and sharpness**:
   Closed rational realizations (`weightU22`, `torusU22`, `holoChamberU22`, `mixedChamberU22`,
   `holoExpansionU22`, `packetExpansionU22`, `weightU3`, `cardPacketU23`) and four sharpness
   theorems including `discreteSeriesChar_u22_swap_ne` and `char_two_weyl_collapse`.

## Main declarations

- `compactWeylPerm`, `compactWeylPerm_inl`, `compactWeylPerm_inr`, `compactWeylPerm_one`,
  `compactWeylPerm_mul`, `compactWeylPerm_inv`, `compactWeylHom`, `compactWeylHom_apply`,
  `compactWeylPerm_injective`, `sign_compactWeylPerm`, `compactWeylSubgroup`,
  `mem_compactWeylSubgroup_iff`, `noncompactSwap`, `noncompactSwap_props`,
  `card_compactWeyl`, `compactWeyl_card_ne_zero`, `lPacketCard`,
  `lPacketCard_mul_compactWeyl`, `index_compactWeylSubgroup`.
- `IsRegularWeight`, `IsDominantWeight`, `IsCompactDominant`,
  `isRegularWeight_of_dominant`, `eq_one_of_isCompactDominant_perm`,
  `packetSign`, `packetSign_props`.
- `torusMonomial`, `torusMonomial_one`, `torusMonomial_zero`, `torusMonomial_mul`,
  `torusMonomial_add`, `torusMonomial_pow`, `torusMonomial_comp_perm`,
  `fullWeylNum`, `fullWeylNum_eq_det`, `fullWeylNum_perm_param`, `fullWeylNum_perm_torus`,
  `fullWeylNum_pow_comm`, `compactWeylNum`, `compactWeylNum_eq_mul`,
  `compactWeylNum_perm_param`, `compactWeylNum_perm_torus`.
- `ellipticWeylDen`, `ellipticWeylDen_ne_zero_iff`, `ellipticWeylDen_perm`,
  `sumWeylDen`, `sumWeylDen_ne_zero_iff`, `sumWeylDen_perm`,
  `discreteSeriesChar`, `discreteSeriesChar_coset`, `discreteSeriesChar_compact_inv`,
  `sum_signed_compactWeylNum`, `norm_sum_compactWeylNum`,
  `lPacketCharSum`, `lPacketCharSum_eq_fullWeyl`, `lPacketCharSum_weyl_inv`.
- `ChamberParam`, `chamberParam_ext`, `chamberShiftedWeight`, `chamberEvalChar`,
  `weylOrbitCombo`, `weylOrbitCombo_sign_eq`, `OrbitExpansion`, `orbitExpansion_ext`,
  `orbitEvalChar`, `chamberOrbitExpansion`, `lPacketOrbitExpansion`,
  `chamberOrbitExpansion_eval`, `weylOrbitCombo_unique_on_reg`, `orbitExpansion_unique_on_reg`.
- `weylRho`, `weylRho_den_ne_zero`, `fullWeylNum_weylRho_eq_den`, `compactUnitaryChar`,
  `weylDim`, `compactUnitaryChar_weylRho`, `weylDim_dominant_pos`, `expRhoTorus`,
  `expRhoTorus_injective`, `tendsto_compactUnitaryChar_id`.
- `weightU22`, `torusU22`, `torusU22_injective`, `torusU22_swap_injective`,
  `holoChamberU22`, `mixedChamberU22`, `holoExpansionU22`, `packetExpansionU22`,
  `weightU3`, `cardPacketU23`, `ground_weights_dominant`, `ground_u22_chambers_eval`,
  `ground_u22_expansions_eval`, `ground_u23_and_u3_eval`,
  `compactWeylNum_zero_of_inl_eq`, `compactWeylNum_zero_of_inr_eq`,
  `discreteSeriesChar_u22_swap_ne`, `ellipticWeylDen_zero_of_eq`, `char_two_weyl_collapse`.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.EllipticWeylFormula

/-! ### Compact Cartan Weyl group, coset index, and Harish-Chandra parameters -/

/-- Block-diagonal embedding of $W_K \simeq \mathfrak{S}_p \times \mathfrak{S}_q$ into
  $W_G \simeq \mathfrak{S}_{p+q}$ on `Fin p ⊕ Fin q`. -/
def compactWeylPerm {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : Equiv.Perm (Fin p ⊕ Fin q) :=
  Equiv.sumCongr w.1 w.2
/-- Action of `compactWeylPerm` on the left `Fin p` block. -/
@[scoped simp] theorem compactWeylPerm_inl {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (i : Fin p) :
    compactWeylPerm w (Sum.inl i) = Sum.inl (w.1 i) := rfl
/-- Action of `compactWeylPerm` on the right `Fin q` block. -/
@[scoped simp] theorem compactWeylPerm_inr {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (j : Fin q) :
    compactWeylPerm w (Sum.inr j) = Sum.inr (w.2 j) := rfl
/-- `compactWeylPerm` sends `1` to `1`. -/
@[scoped simp] theorem compactWeylPerm_one (p q : ℕ) :
    compactWeylPerm (1 : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) = 1 :=
  Equiv.ext (fun x => Sum.casesOn x (fun _ => rfl) (fun _ => rfl))
/-- `compactWeylPerm` preserves multiplication. -/
theorem compactWeylPerm_mul {p q : ℕ} (w₁ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactWeylPerm (w₁ * w₂) = compactWeylPerm w₁ * compactWeylPerm w₂ :=
  Equiv.ext (fun x => Sum.casesOn x (fun _ => rfl) (fun _ => rfl))
/-- `compactWeylPerm` preserves inversion. -/
theorem compactWeylPerm_inv {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactWeylPerm w⁻¹ = (compactWeylPerm w)⁻¹ :=
  Equiv.ext (fun x => Sum.casesOn x (fun _ => rfl) (fun _ => rfl))
/-- Group homomorphism embedding $W_K$ into $W_G$. -/
def compactWeylHom (p q : ℕ) :
    Equiv.Perm (Fin p) × Equiv.Perm (Fin q) →* Equiv.Perm (Fin p ⊕ Fin q) where
  toFun := compactWeylPerm
  map_one' := compactWeylPerm_one p q
  map_mul' := compactWeylPerm_mul
/-- Evaluation of `compactWeylHom` agrees with `compactWeylPerm`. -/
@[scoped simp] theorem compactWeylHom_apply {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : compactWeylHom p q w = compactWeylPerm w := rfl
/-- The block-diagonal embedding `compactWeylPerm` is injective. -/
theorem compactWeylPerm_injective {p q : ℕ} : Function.Injective (@compactWeylPerm p q) := by
  intro w₁ w₂ h
  ext x
  · exact congrArg Fin.val (Sum.inl.inj (Equiv.congr_fun h (Sum.inl x)))
  · exact congrArg Fin.val (Sum.inr.inj (Equiv.congr_fun h (Sum.inr x)))
/-- Permutation sign is multiplicative across the two blocks of `compactWeylPerm`. -/
theorem sign_compactWeylPerm {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (compactWeylPerm w) = Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 :=
  Equiv.Perm.sign_sumCongr w.1 w.2
/-- Compact Weyl subgroup $W_K \le W_G$ inside `Equiv.Perm (Fin p ⊕ Fin q)`. -/
def compactWeylSubgroup (p q : ℕ) : Subgroup (Equiv.Perm (Fin p ⊕ Fin q)) :=
  (compactWeylHom p q).range
/-- Membership in `compactWeylSubgroup p q` holds iff both `Fin p` and `Fin q` blocks are
  preserved. -/
theorem mem_compactWeylSubgroup_iff {p q : ℕ} {σ : Equiv.Perm (Fin p ⊕ Fin q)} :
    σ ∈ compactWeylSubgroup p q ↔ (∀ i : Fin p, ∃ i' : Fin p, σ (Sum.inl i) = Sum.inl i') ∧
      (∀ j : Fin q, ∃ j' : Fin q, σ (Sum.inr j) = Sum.inr j') := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun i => ⟨w.1 i, rfl⟩, fun j => ⟨w.2 j, rfl⟩⟩
  · rintro ⟨hinl, hinr⟩
    have hinl_inv : ∀ i : Fin p, ∃ i' : Fin p, σ.symm (Sum.inl i) = Sum.inl i' := fun i => by
      cases h : σ.symm (Sum.inl i) with
      | inl i' => exact ⟨i', rfl⟩
      | inr j =>
        obtain ⟨j', hj'⟩ := hinr j
        have h1 : σ (σ.symm (Sum.inl i)) = σ (Sum.inr j) := congrArg σ h
        rw [σ.apply_symm_apply, hj'] at h1
        exact nomatch h1
    have hinr_inv : ∀ j : Fin q, ∃ j' : Fin q, σ.symm (Sum.inr j) = Sum.inr j' := fun j => by
      cases h : σ.symm (Sum.inr j) with
      | inl i =>
        obtain ⟨i', hi'⟩ := hinl i
        have h1 : σ (σ.symm (Sum.inr j)) = σ (Sum.inl i) := congrArg σ h
        rw [σ.apply_symm_apply, hi'] at h1
        exact nomatch h1
      | inr j' => exact ⟨j', rfl⟩
    let e₁ : Equiv.Perm (Fin p) :=
      { toFun := fun i => Classical.choose (hinl i)
        invFun := fun i => Classical.choose (hinl_inv i)
        left_inv := fun i => Sum.inl.inj (by
          rw [← Classical.choose_spec (hinl_inv _), ← Classical.choose_spec (hinl i),
            σ.symm_apply_apply])
        right_inv := fun i => Sum.inl.inj (by
          rw [← Classical.choose_spec (hinl _), ← Classical.choose_spec (hinl_inv i),
            σ.apply_symm_apply]) }
    let e₂ : Equiv.Perm (Fin q) :=
      { toFun := fun j => Classical.choose (hinr j)
        invFun := fun j => Classical.choose (hinr_inv j)
        left_inv := fun j => Sum.inr.inj (by
          rw [← Classical.choose_spec (hinr_inv _), ← Classical.choose_spec (hinr j),
            σ.symm_apply_apply])
        right_inv := fun j => Sum.inr.inj (by
          rw [← Classical.choose_spec (hinr _), ← Classical.choose_spec (hinr_inv j),
            σ.apply_symm_apply]) }
    refine ⟨(e₁, e₂), ?_⟩
    ext x
    cases x with
    | inl i => exact (Classical.choose_spec (hinl i)).symm
    | inr j => exact (Classical.choose_spec (hinr j)).symm
/-- Non-compact root reflection exchanging `Sum.inl i` and `Sum.inr j`. -/
def noncompactSwap {p q : ℕ} (i : Fin p) (j : Fin q) : Equiv.Perm (Fin p ⊕ Fin q) :=
  Equiv.swap (Sum.inl i) (Sum.inr j)
/-- Every non-compact root swap is an odd involution outside `compactWeylSubgroup`. -/
theorem noncompactSwap_props {p q : ℕ} (i : Fin p) (j : Fin q) :
    noncompactSwap i j * noncompactSwap i j = 1 ∧ Equiv.Perm.sign (noncompactSwap i j) = -1 ∧
      noncompactSwap i j ∉ compactWeylSubgroup p q := by
  refine ⟨?_, Equiv.Perm.sign_swap (by simp), ?_⟩
  · ext x
    simp [noncompactSwap]
  · intro hmem
    obtain ⟨hinl, _⟩ := mem_compactWeylSubgroup_iff.mp hmem
    obtain ⟨i', hi'⟩ := hinl i
    simp [noncompactSwap] at hi'
/-- Cardinality `p! * q!` of the compact Weyl product group. -/
theorem card_compactWeyl (p q : ℕ) :
    Fintype.card (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) = p.factorial * q.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
/-- In characteristic zero, `p! * q!` is nonzero in `K`. -/
theorem compactWeyl_card_ne_zero (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    ((p.factorial * q.factorial : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))
/-- Number $\binom{p+q}{p}$ of discrete-series chambers in a regular $L$-packet of $U(p, q)$. -/
def lPacketCard (p q : ℕ) : ℕ := (p + q).choose p
/-- Product of `lPacketCard p q = (p + q).choose p` and `p! * q!` equals `(p + q)!`. -/
theorem lPacketCard_mul_compactWeyl (p q : ℕ) :
    lPacketCard p q * (p.factorial * q.factorial) = (p + q).factorial ∧
      (p + q).choose p * (p.factorial * q.factorial) = (p + q).factorial := by
  have h : (p + q).choose p * (p.factorial * q.factorial) = (p + q).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at h1
    linarith
  exact ⟨h, h⟩
/-- Subgroup index `[W_G : W_K]` of `compactWeylSubgroup p q` equals `lPacketCard p q`. -/
theorem index_compactWeylSubgroup (p q : ℕ) :
    (compactWeylSubgroup p q).index = lPacketCard p q := by
  have hidx := Subgroup.index_mul_card (compactWeylSubgroup p q)
  have hG : Nat.card (Equiv.Perm (Fin p ⊕ Fin q)) = (p + q).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  have hK : Nat.card (compactWeylSubgroup p q) = p.factorial * q.factorial := by
    have heq : compactWeylSubgroup p q ≃ (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :=
      (Equiv.ofInjective (compactWeylHom p q) compactWeylPerm_injective).symm
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, card_compactWeyl]
  rw [hG, hK] at hidx
  have hpos : 0 < p.factorial * q.factorial :=
    Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)
  exact Nat.eq_of_mul_eq_mul_right hpos (hidx.trans (lPacketCard_mul_compactWeyl p q).1.symm)
/-- Regularity predicate (`Function.Injective`) for Harish-Chandra integral parameters. -/
def IsRegularWeight {ι : Type*} (lam : ι → ℤ) : Prop := Function.Injective lam
/-- Strictly decreasing $G$-dominance predicate on `Fin n`. -/
def IsDominantWeight {n : ℕ} (lam : Fin n → ℤ) : Prop := StrictAnti lam
/-- Blockwise strictly decreasing compact-dominance predicate on `Fin p ⊕ Fin q`. -/
def IsCompactDominant {p q : ℕ} (lam : Fin p ⊕ Fin q → ℤ) : Prop :=
  StrictAnti (lam ∘ Sum.inl) ∧ StrictAnti (lam ∘ Sum.inr)
/-- Every dominant weight on `Fin n` is regular. -/
theorem isRegularWeight_of_dominant {n : ℕ} {lam : Fin n → ℤ}
    (h : IsDominantWeight lam) : IsRegularWeight lam := h.injective
private theorem strictAnti_perm_eq_one {n : ℕ} {f : Fin n → ℤ} {σ : Equiv.Perm (Fin n)}
    (hf : StrictAnti f) (hfσ : StrictAnti (f ∘ σ)) : σ = 1 := by
  have hmono : StrictMono σ := fun i j hij => by
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · exact lt_asymm (hfσ hij) (hf hlt)
    · exact (ne_of_lt hij) (σ.injective heq.symm)
  let o : Fin n ≃o Fin n := { toEquiv := σ, map_rel_iff' := hmono.le_iff_le }
  have ho : o = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  ext i
  exact congrArg (fun e : Fin n ≃o Fin n => (e i : ℕ)) ho
/-- Uniqueness of compact-dominant Harish-Chandra representatives in each $W_K$-orbit. -/
theorem eq_one_of_isCompactDominant_perm {p q : ℕ} {lam : Fin p ⊕ Fin q → ℤ}
    {w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)}
    (hlam : IsCompactDominant lam) (hw : IsCompactDominant (lam ∘ compactWeylPerm w)) : w = 1 :=
  Prod.ext (strictAnti_perm_eq_one hlam.1 hw.1) (strictAnti_perm_eq_one hlam.2 hw.2)
/-- Harish-Chandra's discrete-series sign constant $\varepsilon(p, q) = (-1)^{pq}$. -/
def packetSign (p q : ℕ) : ℤ := (-1 : ℤ) ^ (p * q)
/-- Involutive square, symmetry, and even-block positivity of `packetSign`. -/
theorem packetSign_props (p q k : ℕ) :
    packetSign p q ^ 2 = 1 ∧ packetSign p q = packetSign q p ∧ packetSign p (2 * k) = 1 := by
  refine ⟨?_, by simp [packetSign, Nat.mul_comm], ?_⟩
  · unfold packetSign
    rw [← pow_mul, mul_comm (p * q) 2, pow_mul]
    norm_num
  · unfold packetSign
    rw [show p * (2 * k) = 2 * (p * k) by ring, pow_mul]
    norm_num

/-! ### Laurent torus monomials, Weyl numerators, and elliptic Weyl denominators -/
/-- Laurent character monomial $\prod_i u_i^{\lambda_i}$ on `u : ι → Kˣ`. -/
def torusMonomial {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    (u : ι → Kˣ) (lam : ι → ℤ) : K :=
  ∏ i : ι, ((u i ^ lam i : Kˣ) : K)
/-- At `u = 1`, `torusMonomial` evaluates to `1`. -/
@[scoped simp]
theorem torusMonomial_one {ι : Type*} [Fintype ι] {K : Type*} [CommRing K] (lam : ι → ℤ) :
    torusMonomial (fun _ : ι => (1 : Kˣ)) lam = 1 := by simp [torusMonomial]
/-- At `lam = 0`, `torusMonomial` evaluates to `1`. -/
@[scoped simp]
theorem torusMonomial_zero {ι : Type*} [Fintype ι] {K : Type*} [CommRing K] (u : ι → Kˣ) :
    torusMonomial u 0 = 1 := by simp [torusMonomial]
/-- Multiplicativity of `torusMonomial` in the torus coordinate `u`. -/
theorem torusMonomial_mul {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    (u₁ u₂ : ι → Kˣ) (lam : ι → ℤ) :
    torusMonomial (fun i => u₁ i * u₂ i) lam = torusMonomial u₁ lam * torusMonomial u₂ lam := by
  unfold torusMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [mul_zpow, Units.val_mul])
/-- Multiplicativity of `torusMonomial` under weight addition. -/
theorem torusMonomial_add {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    (u : ι → Kˣ) (lam₁ lam₂ : ι → ℤ) :
    torusMonomial u (lam₁ + lam₂) = torusMonomial u lam₁ * torusMonomial u lam₂ := by
  unfold torusMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [Pi.add_apply, zpow_add, Units.val_mul])
/-- Power compatibility `torusMonomial (u ^ r) lam = (torusMonomial u lam) ^ r`. -/
theorem torusMonomial_pow {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    (u : ι → Kˣ) (lam : ι → ℤ) (r : ℕ) :
    torusMonomial (fun i => u i ^ r) lam = torusMonomial u lam ^ r := by
  unfold torusMonomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  dsimp only
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (u i ^ lam i), ← zpow_natCast (u i),
    ← zpow_mul, ← zpow_mul, mul_comm (r : ℤ) (lam i)]
private theorem torusMonomial_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {K : Type*} [CommRing K] (e : ι₁ ≃ ι₂) (u : ι₂ → Kˣ) (lam : ι₂ → ℤ) :
    torusMonomial (u ∘ e) (lam ∘ e) = torusMonomial u lam :=
  e.prod_comp (fun i => ((u i ^ lam i : Kˣ) : K))
/-- Contragredient Weyl equivariance of `torusMonomial` under `σ : Equiv.Perm ι`. -/
theorem torusMonomial_comp_perm {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    (σ : Equiv.Perm ι) (u : ι → Kˣ) (lam : ι → ℤ) :
    torusMonomial u (lam ∘ σ) = torusMonomial (u ∘ σ.symm) lam := by
  have h := torusMonomial_equiv σ (u ∘ σ.symm) lam
  have hu : (u ∘ σ.symm) ∘ σ = u := funext (fun i => by simp)
  rwa [hu] at h
private theorem prod_zpow_sum {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G]
    (v : G) (g : ι → ℤ) : (∏ i : ι, v ^ g i) = v ^ (∑ i : ι, g i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
/-- Full Weyl alternating numerator summing signed torus monomials over `Equiv.Perm ι`. -/
def fullWeylNum {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (lam : ι → ℤ) (u : ι → Kˣ) : K :=
  ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * torusMonomial u (lam ∘ σ)
/-- Determinant representation of `fullWeylNum` as the Schur-Weyl alternant
  $\det(u_i^{\lambda_j})$. -/
theorem fullWeylNum_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (lam : ι → ℤ) (u : ι → Kˣ) :
    fullWeylNum lam u = (Matrix.of fun i j : ι => ((u i ^ lam j : Kˣ) : K)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl
/-- Skew-symmetry of `fullWeylNum` under permuting the weight `lam`. -/
theorem fullWeylNum_perm_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [CommRing K] (lam : ι → ℤ) (u : ι → Kˣ) (τ : Equiv.Perm ι) :
    fullWeylNum (lam ∘ τ) u = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K) * fullWeylNum lam u := by
  rw [fullWeylNum_eq_det, fullWeylNum_eq_det]
  have hsub : (Matrix.of fun i j : ι => ((u i ^ (lam ∘ τ) j : Kˣ) : K)).transpose =
      (Matrix.of fun i j : ι => ((u i ^ lam j : Kˣ) : K)).transpose.submatrix τ id := rfl
  rw [← Matrix.det_transpose (Matrix.of fun i j : ι => ((u i ^ (lam ∘ τ) j : Kˣ) : K)),
    hsub, Matrix.det_permute, Matrix.det_transpose]
/-- Skew-symmetry of `fullWeylNum` under permuting the torus point `u`. -/
theorem fullWeylNum_perm_torus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [CommRing K] (lam : ι → ℤ) (u : ι → Kˣ) (τ : Equiv.Perm ι) :
    fullWeylNum lam (u ∘ τ) = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K) * fullWeylNum lam u := by
  rw [fullWeylNum_eq_det, fullWeylNum_eq_det]
  have hsub : (Matrix.of fun i j : ι => (((u ∘ τ) i ^ lam j : Kˣ) : K)) =
      (Matrix.of fun i j : ι => ((u i ^ lam j : Kˣ) : K)).submatrix τ id := rfl
  rw [hsub, Matrix.det_permute]
/-- Weyl principal-specialization reciprocity for `fullWeylNum` along powers of `q : Kˣ`. -/
theorem fullWeylNum_pow_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [CommRing K] (q : Kˣ) (lam μ : ι → ℤ) :
    fullWeylNum lam (fun i => q ^ μ i) = fullWeylNum μ (fun i => q ^ lam i) := by
  unfold fullWeylNum
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  unfold torusMonomial
  have hhom : ∀ f : ι → Kˣ, (∏ i : ι, (f i : K)) = ((∏ i : ι, f i : Kˣ) : K) :=
    fun f => (map_prod (Units.coeHom K) f Finset.univ).symm
  rw [hhom, hhom]
  congr 1
  have hl : (∏ i : ι, (q ^ μ i) ^ lam (σ⁻¹ i)) = q ^ (∑ i : ι, μ i * lam (σ⁻¹ i)) := by
    simp_rw [← zpow_mul]
    exact prod_zpow_sum q (fun i => μ i * lam (σ⁻¹ i))
  have hr : (∏ i : ι, (q ^ lam i) ^ μ (σ i)) = q ^ (∑ i : ι, lam i * μ (σ i)) := by
    simp_rw [← zpow_mul]
    exact prod_zpow_sum q (fun i => lam i * μ (σ i))
  dsimp only [Function.comp_apply]
  rw [hl, hr]
  congr 1
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
/-- Compact Weyl alternating numerator on `Fin p ⊕ Fin q` over $W_K$. -/
def compactWeylNum {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ) : K :=
  ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
    (((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℤ) : K) *
      torusMonomial u (lam ∘ compactWeylPerm w)
/-- Block factorization of `compactWeylNum` into $U(p)$ and $U(q)$ `fullWeylNum` factors. -/
theorem compactWeylNum_eq_mul {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ) : compactWeylNum lam u =
      fullWeylNum (lam ∘ Sum.inl) (u ∘ Sum.inl) * fullWeylNum (lam ∘ Sum.inr) (u ∘ Sum.inr) := by
  unfold compactWeylNum fullWeylNum
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun w₁ _ => Finset.sum_congr rfl (fun w₂ _ => ?_))
  have hmon : torusMonomial u (lam ∘ compactWeylPerm (w₁, w₂)) =
      torusMonomial (u ∘ Sum.inl) ((lam ∘ Sum.inl) ∘ w₁) *
        torusMonomial (u ∘ Sum.inr) ((lam ∘ Sum.inr) ∘ w₂) := by
    unfold torusMonomial
    rw [Fintype.prod_sum_type]
    rfl
  rw [hmon, Units.val_mul, Int.cast_mul]
  ring
/-- Skew-symmetry of `compactWeylNum` under permuting `lam` by `compactWeylPerm w₀`. -/
theorem compactWeylNum_perm_param {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (w₀ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : compactWeylNum (lam ∘ compactWeylPerm w₀) u =
      (((Equiv.Perm.sign w₀.1 * Equiv.Perm.sign w₀.2 : ℤˣ) : ℤ) : K) * compactWeylNum lam u := by
  rw [compactWeylNum_eq_mul, compactWeylNum_eq_mul]
  change fullWeylNum ((lam ∘ Sum.inl) ∘ w₀.1) (u ∘ Sum.inl) *
      fullWeylNum ((lam ∘ Sum.inr) ∘ w₀.2) (u ∘ Sum.inr) = _
  rw [fullWeylNum_perm_param, fullWeylNum_perm_param, Units.val_mul, Int.cast_mul]
  ring
/-- Skew-symmetry of `compactWeylNum` under permuting `u` by `compactWeylPerm w₀`. -/
theorem compactWeylNum_perm_torus {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (w₀ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : compactWeylNum lam (u ∘ compactWeylPerm w₀) =
      (((Equiv.Perm.sign w₀.1 * Equiv.Perm.sign w₀.2 : ℤˣ) : ℤ) : K) * compactWeylNum lam u := by
  rw [compactWeylNum_eq_mul, compactWeylNum_eq_mul]
  change fullWeylNum (lam ∘ Sum.inl) ((u ∘ Sum.inl) ∘ w₀.1) *
      fullWeylNum (lam ∘ Sum.inr) ((u ∘ Sum.inr) ∘ w₀.2) = _
  rw [fullWeylNum_perm_torus, fullWeylNum_perm_torus, Units.val_mul, Int.cast_mul]
  ring
/-- Reference elliptic Weyl / Vandermonde denominator $\prod_{i < j} (u_i - u_j)$ on `Fin n`. -/
def ellipticWeylDen {n : ℕ} {K : Type*} [CommRing K] (u : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (u i - u j)
private theorem ellipticWeylDen_eq_det_vandermonde_rev {n : ℕ} {K : Type*} [CommRing K]
    (u : Fin n → K) : ellipticWeylDen u = (Matrix.vandermonde (u ∘ Fin.revPerm)).det := by
  rw [Matrix.det_vandermonde]
  unfold ellipticWeylDen
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (u i - u j)) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
        (u p.1 - u p.2) := by
    rw [Finset.prod_filter, Finset.prod_product]
    exact Finset.prod_congr rfl (fun i _ => by rw [← Finset.prod_filter])
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((u ∘ Fin.revPerm) j - (u ∘ Fin.revPerm) i)) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
        (u (Fin.rev p.2) - u (Fin.rev p.1)) := by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp
  rw [h1, h2]
  refine Finset.prod_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_ (fun p _ => by simp [Fin.rev_rev])
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Fin.rev_injective (Prod.mk.inj heq).2) (Fin.rev_injective (Prod.mk.inj heq).1)
  · intro q hq
    refine ⟨(q.2.rev, q.1.rev), ?_, Prod.ext (Fin.rev_rev q.1) (Fin.rev_rev q.2)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
    exact Fin.rev_lt_rev.mpr hq
/-- Over a field, `ellipticWeylDen u` is nonzero iff `u` is injective. -/
theorem ellipticWeylDen_ne_zero_iff {n : ℕ} {K : Type*} [Field K] {u : Fin n → K} :
    ellipticWeylDen u ≠ 0 ↔ Function.Injective u := by
  rw [ellipticWeylDen_eq_det_vandermonde_rev, Matrix.det_vandermonde_ne_zero_iff]
  refine ⟨fun hinj i₁ i₂ heq => Fin.revPerm.injective (hinj (by simp [heq])),
    fun hinj => hinj.comp Fin.revPerm.injective⟩
/-- Permutation skew-symmetry of `ellipticWeylDen` under `σ : Equiv.Perm (Fin n)`. -/
theorem ellipticWeylDen_perm {n : ℕ} {K : Type*} [CommRing K]
    (u : Fin n → K) (σ : Equiv.Perm (Fin n)) : ellipticWeylDen (u ∘ σ) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * ellipticWeylDen u := by
  rw [ellipticWeylDen_eq_det_vandermonde_rev, ellipticWeylDen_eq_det_vandermonde_rev]
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.symm.trans (σ.trans Fin.revPerm)
  have hsub : Matrix.vandermonde ((u ∘ σ) ∘ Fin.revPerm) =
      (Matrix.vandermonde (u ∘ Fin.revPerm)).submatrix τ id := by
    ext i j
    simp [Matrix.vandermonde, τ]
  have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr Fin.revPerm σ
  rw [hsub, Matrix.det_permute, hsign]
/-- Elliptic Weyl denominator on `Fin p ⊕ Fin q` induced via `finSumFinEquiv`. -/
def sumWeylDen {p q : ℕ} {K : Type*} [CommRing K] (u : Fin p ⊕ Fin q → K) : K :=
  ellipticWeylDen (u ∘ finSumFinEquiv.symm)
/-- Over a field, `sumWeylDen u` is nonzero iff `u` is injective. -/
theorem sumWeylDen_ne_zero_iff {p q : ℕ} {K : Type*} [Field K] {u : Fin p ⊕ Fin q → K} :
    sumWeylDen u ≠ 0 ↔ Function.Injective u := by
  rw [sumWeylDen, ellipticWeylDen_ne_zero_iff]
  refine ⟨fun hinj x₁ x₂ heq => finSumFinEquiv.injective (hinj (by simp [heq])),
    fun hinj => hinj.comp finSumFinEquiv.symm.injective⟩
/-- Skew-symmetry of `sumWeylDen` under `τ : Equiv.Perm (Fin p ⊕ Fin q)`. -/
theorem sumWeylDen_perm {p q : ℕ} {K : Type*} [CommRing K]
    (u : Fin p ⊕ Fin q → K) (τ : Equiv.Perm (Fin p ⊕ Fin q)) :
    sumWeylDen (u ∘ τ) = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K) * sumWeylDen u := by
  unfold sumWeylDen
  let τ' : Equiv.Perm (Fin (p + q)) := finSumFinEquiv.symm.trans (τ.trans finSumFinEquiv)
  have hcomp : (u ∘ τ) ∘ finSumFinEquiv.symm = (u ∘ finSumFinEquiv.symm) ∘ τ' := by
    ext k
    simp [τ']
  have hsign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by simp [τ']
  rw [hcomp, ellipticWeylDen_perm, hsign]
/-- Harish-Chandra's discrete-series elliptic character on $T_{\mathrm{reg}} \subset U(p, q)$
  (*Acta Math.* 116, Theorem 16), guarded via `Units.mk0`. -/
def discreteSeriesChar (p q : ℕ) {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin p ⊕ Fin q)) (lam : Fin p ⊕ Fin q → ℤ)
    (u : Fin p ⊕ Fin q → Kˣ) (hu : Function.Injective (fun i => (u i : K))) : K :=
  (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
    compactWeylNum (lam ∘ σ) u *
    ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹
private theorem val_inv_units_mk0 {K : Type*} [Field K] (d : K) (hd : d ≠ 0) :
    (↑(Units.mk0 d hd)⁻¹ : K) = d⁻¹ :=
  Units.val_inv_eq_inv_val (Units.mk0 d hd)
private theorem int_units_sq_cast {K : Type*} [Ring K] (s : ℤˣ) :
    (((s : ℤ) : K)) * (((s : ℤ) : K)) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp
private theorem units_mk0_sign_mul_inv {K : Type*} [Field K] (s : ℤˣ) {d d' : K}
    (hd : d ≠ 0) (hd' : d' ≠ 0) (heq : d' = (((s : ℤ) : K)) * d) :
    (↑(Units.mk0 d' hd')⁻¹ : K) = (((s : ℤ) : K)) * ↑(Units.mk0 d hd)⁻¹ := by
  have hs_ne : (((s : ℤ) : K)) ≠ 0 := fun hz => by
    have h1 := int_units_sq_cast (K := K) s
    rw [hz, zero_mul] at h1
    exact zero_ne_one h1
  let us : Kˣ := Units.mk0 (((s : ℤ) : K)) hs_ne
  have hus_inv : us⁻¹ = us := inv_eq_of_mul_eq_one_right (Units.ext (int_units_sq_cast s))
  have hprod : Units.mk0 d' hd' = us * Units.mk0 d hd := Units.ext heq
  rw [hprod, mul_inv_rev, hus_inv, Units.val_mul, mul_comm]
  exact rfl
/-- Right coset invariance of `discreteSeriesChar` on $W_G / W_K$. -/
theorem discreteSeriesChar_coset {p q : ℕ} {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin p ⊕ Fin q)) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (hu : Function.Injective (fun i => (u i : K))) :
    discreteSeriesChar p q (σ * compactWeylPerm w) lam u hu =
      discreteSeriesChar p q σ lam u hu := by
  unfold discreteSeriesChar
  have hcomp : lam ∘ (σ * compactWeylPerm w) = (lam ∘ σ) ∘ compactWeylPerm w := rfl
  rw [hcomp, compactWeylNum_perm_param, map_mul, sign_compactWeylPerm]
  let sw : ℤˣ := Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2
  change (packetSign p q : K) * (((Equiv.Perm.sign σ * sw : ℤˣ) : ℤ) : K) *
      ((((sw : ℤ) : K)) * compactWeylNum (lam ∘ σ) u) *
      ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹ = _
  rw [Units.val_mul, Int.cast_mul]
  linear_combination (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
    compactWeylNum (lam ∘ σ) u *
    ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹ *
    int_units_sq_cast (K := K) sw
/-- Compact Weyl invariance of `discreteSeriesChar` on $T_{\mathrm{reg}}$. -/
theorem discreteSeriesChar_compact_inv {p q : ℕ} {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin p ⊕ Fin q)) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (hu : Function.Injective (fun i => (u i : K)))
    (hw : Function.Injective (fun i => ((u ∘ compactWeylPerm w) i : K))) :
    discreteSeriesChar p q σ lam (u ∘ compactWeylPerm w) hw =
      discreteSeriesChar p q σ lam u hu := by
  unfold discreteSeriesChar
  rw [compactWeylNum_perm_torus]
  let sw : ℤˣ := Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2
  have hden : sumWeylDen (fun i => ((u ∘ compactWeylPerm w) i : K)) =
      (((sw : ℤ) : K)) * sumWeylDen (fun i => (u i : K)) := by
    have h1 := sumWeylDen_perm (fun i => (u i : K)) (compactWeylPerm w)
    rwa [sign_compactWeylPerm] at h1
  rw [units_mk0_sign_mul_inv sw (sumWeylDen_ne_zero_iff.mpr hu)
    (sumWeylDen_ne_zero_iff.mpr hw) hden]
  linear_combination (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
    compactWeylNum (lam ∘ σ) u *
    ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹ *
    int_units_sq_cast (K := K) sw

/-! ### Exact $L$-packet numerator cancellation and $W_G$-stability -/
/-- Summing signed chamber numerators across $W_G$ yields `(p! * q!) * fullWeylNum lam u`. -/
theorem sum_signed_compactWeylNum {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ) : (∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * compactWeylNum (lam ∘ σ) u) =
      ((p.factorial * q.factorial : ℕ) : K) * fullWeylNum lam u := by
  unfold compactWeylNum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      (∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
          ((((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℤ) : K) *
            torusMonomial u ((lam ∘ σ) ∘ compactWeylPerm w))) = fullWeylNum lam u := by
    intro w
    unfold fullWeylNum
    symm
    let eR : Equiv.Perm (Fin p ⊕ Fin q) ≃ Equiv.Perm (Fin p ⊕ Fin q) :=
      { toFun := fun σ => σ * compactWeylPerm w
        invFun := fun σ => σ * (compactWeylPerm w)⁻¹
        left_inv := fun σ => mul_inv_cancel_right σ (compactWeylPerm w)
        right_inv := fun σ => inv_mul_cancel_right σ (compactWeylPerm w) }
    rw [← Equiv.sum_comp eR]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have heR : eR σ = σ * compactWeylPerm w := rfl
    have hcomp : lam ∘ (σ * compactWeylPerm w) = (lam ∘ σ) ∘ compactWeylPerm w := rfl
    have hsign : (((Equiv.Perm.sign (σ * compactWeylPerm w) : ℤˣ) : ℤ) : K) =
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
          (((Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2 : ℤˣ) : ℤ) : K) := by
      rw [map_mul, sign_compactWeylPerm, Units.val_mul, Int.cast_mul]
    rw [heR, hcomp, hsign, mul_assoc]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, card_compactWeyl, nsmul_eq_mul]
/-- Dividing the signed chamber numerator sum by `p! * q!` recovers `fullWeylNum lam u`. -/
theorem norm_sum_compactWeylNum {p q : ℕ} {K : Type*} [Field K] [CharZero K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ) : (∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * compactWeylNum (lam ∘ σ) u) *
      ↑(Units.mk0 ((p.factorial * q.factorial : ℕ) : K)
        (compactWeyl_card_ne_zero p q K))⁻¹ = fullWeylNum lam u := by
  rw [sum_signed_compactWeylNum]
  let c : Kˣ := Units.mk0 ((p.factorial * q.factorial : ℕ) : K) (compactWeyl_card_ne_zero p q K)
  have hc : ((p.factorial * q.factorial : ℕ) : K) * ↑c⁻¹ = 1 :=
    congrArg Units.val (mul_inv_cancel c)
  linear_combination fullWeylNum lam u * hc
/-- Normalized discrete-series $L$-packet character sum across $\Pi_{p,q}(\lambda)$ on
  $T_{\mathrm{reg}}$, guarded via `Units.mk0`. -/
def lPacketCharSum (p q : ℕ) {K : Type*} [Field K] [CharZero K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (hu : Function.Injective (fun i => (u i : K))) : K :=
  (∑ σ : Equiv.Perm (Fin p ⊕ Fin q), discreteSeriesChar p q σ lam u hu) *
    ↑(Units.mk0 ((p.factorial * q.factorial : ℕ) : K) (compactWeyl_card_ne_zero p q K))⁻¹
/-- Exact $L$-packet character formula in terms of `fullWeylNum` and `sumWeylDen`. -/
theorem lPacketCharSum_eq_fullWeyl {p q : ℕ} {K : Type*} [Field K] [CharZero K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (hu : Function.Injective (fun i => (u i : K))) : lPacketCharSum p q lam u hu =
      (packetSign p q : K) * fullWeylNum lam u * ↑(Units.mk0 (sumWeylDen (fun i => (u i : K)))
          (sumWeylDen_ne_zero_iff.mpr hu))⁻¹ := by
  unfold lPacketCharSum discreteSeriesChar
  let dInv : K := ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹
  let cInv : K := ↑(Units.mk0 ((p.factorial * q.factorial : ℕ) : K)
    (compactWeyl_card_ne_zero p q K))⁻¹
  have hpull : (∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
        (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
          compactWeylNum (lam ∘ σ) u * dInv) =
      (packetSign p q : K) * dInv *
        (∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * compactWeylNum (lam ∘ σ) u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change (∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
      (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
        compactWeylNum (lam ∘ σ) u * dInv) * cInv =
    (packetSign p q : K) * fullWeylNum lam u * dInv
  rw [hpull, mul_assoc ((packetSign p q : K) * dInv), norm_sum_compactWeylNum]
  ring

/-- Harish-Chandra / Shelstad $L$-packet stability on $T_{\mathrm{reg}}$: `lPacketCharSum`
  is completely invariant under every full Weyl permutation $\tau \in W_G$. -/
theorem lPacketCharSum_weyl_inv {p q : ℕ} {K : Type*} [Field K] [CharZero K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ) (τ : Equiv.Perm (Fin p ⊕ Fin q))
    (hu : Function.Injective (fun i => (u i : K)))
    (hτ : Function.Injective (fun i => ((u ∘ τ) i : K))) :
    lPacketCharSum p q lam (u ∘ τ) hτ = lPacketCharSum p q lam u hu := by
  rw [lPacketCharSum_eq_fullWeyl, lPacketCharSum_eq_fullWeyl, fullWeylNum_perm_torus]
  have hden : sumWeylDen (fun i => ((u ∘ τ) i : K)) =
      (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K) * sumWeylDen (fun i => (u i : K)) :=
    sumWeylDen_perm (fun i => (u i : K)) τ
  rw [units_mk0_sign_mul_inv (Equiv.Perm.sign τ) (sumWeylDen_ne_zero_iff.mpr hu)
    (sumWeylDen_ne_zero_iff.mpr hτ) hden]
  linear_combination (packetSign p q : K) * fullWeylNum lam u *
    ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹ *
    int_units_sq_cast (K := K) (Equiv.Perm.sign τ)

/-! ### Chamber parameterizations, regular-torus uniqueness, and $U(n)$ Weyl dimension -/

/-- Parameterized discrete-series chamber pairing `baseWeight` with `chamberPerm`. -/
structure ChamberParam (p q : ℕ) where
  /-- Underlying Harish-Chandra integral weight $\lambda \in X^*(T)$. -/
  baseWeight : Fin p ⊕ Fin q → ℤ
  /-- Weyl chamber permutation $\sigma \in W_G$ positioning $\lambda \circ \sigma$. -/
  chamberPerm : Equiv.Perm (Fin p ⊕ Fin q)

/-- Extensionality for `ChamberParam`. -/
@[scoped ext] theorem chamberParam_ext {p q : ℕ} {a b : ChamberParam p q}
    (hw : a.baseWeight = b.baseWeight) (hs : a.chamberPerm = b.chamberPerm) : a = b := by
  cases a
  cases b
  congr

/-- Shifted chamber Harish-Chandra weight `c.baseWeight ∘ c.chamberPerm`. -/
def chamberShiftedWeight {p q : ℕ} (c : ChamberParam p q) : Fin p ⊕ Fin q → ℤ :=
  c.baseWeight ∘ c.chamberPerm

/-- Discrete-series regular elliptic character attached to `c : ChamberParam p q`. -/
def chamberEvalChar {p q : ℕ} {K : Type*} [Field K] (c : ChamberParam p q)
    (u : Fin p ⊕ Fin q → Kˣ) (hu : Function.Injective (fun i => (u i : K))) : K :=
  discreteSeriesChar p q c.chamberPerm c.baseWeight u hu

/-- Weyl-orbit Fourier linear combination $\sum_{\sigma} c(\sigma) u^{\lambda \circ \sigma}$. -/
def weylOrbitCombo {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (lam : ι → ℤ) (coeff : Equiv.Perm ι → K) (u : ι → Kˣ) : K :=
  ∑ σ : Equiv.Perm ι, coeff σ * torusMonomial u (lam ∘ σ)

/-- Specialization of `weylOrbitCombo` to alternating sign coefficients equals `fullWeylNum`. -/
theorem weylOrbitCombo_sign_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (lam : ι → ℤ) (u : ι → Kˣ) :
    weylOrbitCombo lam (fun σ => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)) u = fullWeylNum lam u :=
  rfl

/-- Algebraic Weyl-Fourier numerator expansion of a regular invariant eigendistribution. -/
structure OrbitExpansion (p q : ℕ) (K : Type*) where
  /-- Infinitesimal character weight parameter on `Fin p ⊕ Fin q`. -/
  param : Fin p ⊕ Fin q → ℤ
  /-- Weyl-orbit Fourier coefficients $W_G \to K$ of the numerator $\Delta_G \Theta$. -/
  coeff : Equiv.Perm (Fin p ⊕ Fin q) → K

/-- Extensionality for `OrbitExpansion`. -/
@[scoped ext] theorem orbitExpansion_ext {p q : ℕ} {K : Type*} {E₁ E₂ : OrbitExpansion p q K}
    (hp : E₁.param = E₂.param) (hc : E₁.coeff = E₂.coeff) : E₁ = E₂ := by
  cases E₁
  cases E₂
  congr

/-- Guarded elliptic character value of an `OrbitExpansion` on $T_{\mathrm{reg}}$. -/
def orbitEvalChar {p q : ℕ} {K : Type*} [Field K]
    (E : OrbitExpansion p q K) (u : Fin p ⊕ Fin q → Kˣ)
    (hu : Function.Injective (fun i => (u i : K))) : K :=
  weylOrbitCombo E.param E.coeff u *
    ↑(Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu))⁻¹

/-- Canonical `OrbitExpansion` of a single discrete-series chamber `c : ChamberParam p q`. -/
def chamberOrbitExpansion {p q : ℕ} {K : Type*} [CommRing K]
    (c : ChamberParam p q) : OrbitExpansion p q K where
  param := c.baseWeight
  coeff := fun τ =>
    ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      if τ = c.chamberPerm * compactWeylPerm w then
        (packetSign p q : K) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K)
      else 0

/-- Canonical `OrbitExpansion` of the full stable $L$-packet $\Pi_{p,q}(\lambda)$. -/
def lPacketOrbitExpansion {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) : OrbitExpansion p q K where
  param := lam
  coeff := fun τ => (packetSign p q : K) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : K)

/-- `chamberOrbitExpansion` evaluates to `chamberEvalChar` and `lPacketOrbitExpansion`
  evaluates to `lPacketCharSum`. -/
theorem chamberOrbitExpansion_eval {p q : ℕ} {K : Type*} [Field K] [CharZero K]
    (c : ChamberParam p q) (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    (hu : Function.Injective (fun i => (u i : K))) :
    orbitEvalChar (chamberOrbitExpansion c) u hu = chamberEvalChar c u hu ∧
      orbitEvalChar (lPacketOrbitExpansion lam) u hu = lPacketCharSum p q lam u hu := by
  refine ⟨?_, ?_⟩
  · unfold orbitEvalChar chamberOrbitExpansion weylOrbitCombo
      chamberEvalChar discreteSeriesChar compactWeylNum
    congr 1
    dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_eq_single (c.chamberPerm * compactWeylPerm w)]
    · simp only [↓reduceIte]
      have hcomp : c.baseWeight ∘ (c.chamberPerm * compactWeylPerm w) =
          (c.baseWeight ∘ c.chamberPerm) ∘ compactWeylPerm w := rfl
      rw [hcomp, map_mul, sign_compactWeylPerm, Units.val_mul, Int.cast_mul]
      ring
    · exact fun τ _ hne => by simp [hne]
    · exact fun hnot => absurd (Finset.mem_univ _) hnot
  · rw [lPacketCharSum_eq_fullWeyl]
    unfold orbitEvalChar lPacketOrbitExpansion weylOrbitCombo fullWeylNum
    congr 1
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
private theorem zpow_two_inj {K : Type*} [Field K] [CharZero K] (h2 : (2 : K) ≠ 0) {a b : ℤ}
    (heq : (Units.mk0 (2 : K) h2) ^ a = (Units.mk0 (2 : K) h2) ^ b) : a = b := by
  have hdiff : (Units.mk0 (2 : K) h2) ^ (a - b) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
  by_cases hlt : 0 < a - b
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hlt)
    rw [hn, zpow_natCast] at hdiff
    have hv : (((2 ^ n : ℕ) : K)) = ((1 : ℕ) : K) := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hdiff
    have hnat : 2 ^ n = 1 := Nat.cast_injective hv
    have hgt : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by omega)
    omega
  · by_cases hgt : a - b < 0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr hgt))
      have hinv : (Units.mk0 (2 : K) h2) ^ (-(a - b)) = 1 := by rw [zpow_neg, hdiff, inv_one]
      rw [hn, zpow_natCast] at hinv
      have hv : (((2 ^ n : ℕ) : K)) = ((1 : ℕ) : K) := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hinv
      have hnat : 2 ^ n = 1 := Nat.cast_injective hv
      have hgt2 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by omega)
      omega
    · omega
private theorem base_dot_eq_imp_eq {m : ℕ} {B : ℕ} (hB : 2 ≤ B) {μ₁ μ₂ : Fin m → ℤ}
    (hbnd : ∀ i : Fin m, (μ₁ i - μ₂ i).natAbs < B)
    (hdot : ∑ i : Fin m, ((B ^ (i : ℕ) : ℕ) : ℤ) * μ₁ i =
            ∑ i : Fin m, ((B ^ (i : ℕ) : ℕ) : ℤ) * μ₂ i) : μ₁ = μ₂ := by
  by_contra hne
  have hex : ∃ i : Fin m, μ₁ i - μ₂ i ≠ 0 := by
    by_contra hall
    apply hne
    ext i
    have h0 : μ₁ i - μ₂ i = 0 := not_ne_iff.mp (fun h => hall ⟨i, h⟩)
    linarith
  let Sdiff := Finset.univ.filter (fun i : Fin m => μ₁ i - μ₂ i ≠ 0)
  have hSnonempty : Sdiff.Nonempty :=
    let ⟨i, hi⟩ := hex
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := Sdiff.min' hSnonempty
  have hi₀_ne : μ₁ i₀ - μ₂ i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sdiff hSnonempty)).2
  have hzero : ∑ i : Fin m, ((B ^ (i : ℕ) : ℕ) : ℤ) * (μ₁ i - μ₂ i) = 0 := by
    simpa [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hdot
  have hsplit : ((B ^ (i₀ : ℕ) : ℕ) : ℤ) * (μ₁ i₀ - μ₂ i₀) =
      - ∑ i ∈ Finset.univ.erase i₀, ((B ^ (i : ℕ) : ℕ) : ℤ) * (μ₁ i - μ₂ i) := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun i : Fin m => ((B ^ (i : ℕ) : ℕ) : ℤ) * (μ₁ i - μ₂ i)) (Finset.mem_univ i₀)
    linarith
  have hdvd_rhs : (((B ^ ((i₀ : ℕ) + 1) : ℕ) : ℤ)) ∣
      - ∑ i ∈ Finset.univ.erase i₀, ((B ^ (i : ℕ) : ℕ) : ℤ) * (μ₁ i - μ₂ i) := by
    rw [dvd_neg]
    refine Finset.dvd_sum (fun i hi => ?_)
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    by_cases hdi : μ₁ i - μ₂ i = 0
    · simp [hdi]
    · have hle : (i₀ : ℕ) ≤ (i : ℕ) :=
        Finset.min'_le Sdiff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
      have hne_val : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hi_ne (Fin.ext h.symm)
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow B (by omega))) _
  rw [← hsplit] at hdvd_rhs
  have hpow_ne : ((B ^ (i₀ : ℕ) : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by omega)))
  have hdvd_B : (B : ℤ) ∣ (μ₁ i₀ - μ₂ i₀) := by
    have hmul : ((B ^ (i₀ : ℕ) : ℕ) : ℤ) * (B : ℤ) ∣
        ((B ^ (i₀ : ℕ) : ℕ) : ℤ) * (μ₁ i₀ - μ₂ i₀) := by
      simpa [pow_succ, Nat.cast_mul] using hdvd_rhs
    exact (mul_dvd_mul_iff_left hpow_ne).mp hmul
  have hle_B : B ≤ (μ₁ i₀ - μ₂ i₀).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hi₀_ne) (Int.natCast_dvd.mp hdvd_B)
  exact absurd (hbnd i₀) (not_lt.mpr hle_B)
private theorem indexed_monomial_linear_indep {N m : ℕ} {K : Type*} [Field K] [CharZero K]
    (μ : Fin N → Fin m → ℤ) (hμ : Function.Injective μ) (c : Fin N → K)
    (hreg : ∀ u : Fin m → Kˣ, Function.Injective (fun i => (u i : K)) →
      ∑ s : Fin N, c s * torusMonomial u (μ s) = 0) : c = 0 := by
  let B : ℕ := 2 * (∑ s : Fin N, ∑ i : Fin m, (μ s i).natAbs) + 2
  have hB : 2 ≤ B := by omega
  let E : Fin N → ℤ := fun s => ∑ i : Fin m, ((B ^ (i : ℕ) : ℕ) : ℤ) * μ s i
  have hE_inj : Function.Injective E := fun s₁ s₂ hEq => hμ <|
    base_dot_eq_imp_eq hB (fun i => by
      have h1a := Finset.single_le_sum (f := fun j : Fin m => (μ s₁ j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h1b := Finset.single_le_sum (f := fun s : Fin N => ∑ j : Fin m, (μ s j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s₁)
      have h2a := Finset.single_le_sum (f := fun j : Fin m => (μ s₂ j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2b := Finset.single_le_sum (f := fun s : Fin N => ∑ j : Fin m, (μ s j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s₂)
      have htri := Int.natAbs_sub_le (μ s₁ i) (μ s₂ i)
      omega) hEq
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let v2 : Kˣ := Units.mk0 (2 : K) h2
  let u1 : Fin m → Kˣ := fun i => v2 ^ (B ^ (i : ℕ))
  have hu1_val : ∀ s : Fin N, torusMonomial u1 (μ s) = ((v2 ^ E s : Kˣ) : K) := fun s => by
    unfold torusMonomial
    rw [show (∏ i : Fin m, ((u1 i ^ μ s i : Kˣ) : K)) =
      ((∏ i : Fin m, u1 i ^ μ s i : Kˣ) : K) from
      (map_prod (Units.coeHom K) (fun i => u1 i ^ μ s i) Finset.univ).symm]
    congr 1
    have hterm : ∀ i : Fin m, u1 i ^ μ s i = v2 ^ (((B ^ (i : ℕ) : ℕ) : ℤ) * μ s i) := fun i => by
      dsimp only [u1]
      rw [← zpow_natCast v2, ← zpow_mul]
    simp_rw [hterm]
    exact prod_zpow_sum v2 (fun i : Fin m => ((B ^ (i : ℕ) : ℕ) : ℤ) * μ s i)
  let z : Fin N → K := fun s => torusMonomial u1 (μ s)
  have hz_inj : Function.Injective z := fun s₁ s₂ hzs => by
    have hv : ((v2 ^ E s₁ : Kˣ) : K) = ((v2 ^ E s₂ : Kˣ) : K) := by
      rwa [← hu1_val s₁, ← hu1_val s₂]
    exact hE_inj (zpow_two_inj h2 (Units.ext hv))
  have hmul : (Matrix.vandermonde z).transpose.mulVec (fun s => c s * z s) = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde, Pi.zero_apply]
    have hur_inj : Function.Injective (fun i : Fin m => ((u1 i ^ ((r : ℕ) + 1) : Kˣ) : K)) := by
      intro i₁ i₂ heq
      have hcast : (((2 ^ (B ^ (i₁ : ℕ) * ((r : ℕ) + 1)) : ℕ) : K)) =
          (((2 ^ (B ^ (i₂ : ℕ) * ((r : ℕ) + 1)) : ℕ) : K)) := by
        simpa [u1, v2, ← pow_mul, Units.val_pow_eq_pow_val] using heq
      have hmul_eq : B ^ (i₁ : ℕ) * ((r : ℕ) + 1) = B ^ (i₂ : ℕ) * ((r : ℕ) + 1) :=
        Nat.pow_right_injective (by omega) (Nat.cast_injective hcast)
      exact Fin.ext (Nat.pow_right_injective hB (Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq))
    rw [← hreg (fun i => u1 i ^ ((r : ℕ) + 1)) hur_inj]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [torusMonomial_pow]
    change z s ^ (r : ℕ) * (c s * z s) = c s * z s ^ ((r : ℕ) + 1)
    ring
  let V : Matrix (Fin N) (Fin N) K := (Matrix.vandermonde z).transpose
  have hdet_unit : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz_inj
  have hcz : (fun s => c s * z s) = 0 := by
    rw [← Matrix.one_mulVec (fun s => c s * z s),
      ← Matrix.nonsing_inv_mul V hdet_unit, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  ext s
  have hzs_ne : z s ≠ 0 := by
    rw [show z s = torusMonomial u1 (μ s) from rfl, hu1_val s]
    exact Units.ne_zero _
  exact (mul_eq_zero.mp (congrFun hcz s)).resolve_right hzs_ne

/-- Regular-torus determination of Weyl-orbit Fourier combinations over `[Field K] [CharZero K]`. -/
theorem weylOrbitCombo_unique_on_reg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] [CharZero K] {lam : ι → ℤ} (hlam : IsRegularWeight lam)
    {c₁ c₂ : Equiv.Perm ι → K} (heq : ∀ u : ι → Kˣ, Function.Injective (fun i => (u i : K)) →
      weylOrbitCombo lam c₁ u = weylOrbitCombo lam c₂ u) : c₁ = c₂ := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eP : Fin (Fintype.card (Equiv.Perm ι)) ≃ Equiv.Perm ι :=
    (Fintype.equivFin (Equiv.Perm ι)).symm
  let μ : Fin (Fintype.card (Equiv.Perm ι)) → Fin (Fintype.card ι) → ℤ :=
    fun s j => lam (eP s (eι j))
  have hμ : Function.Injective μ := fun s₁ s₂ h => eP.injective <| Equiv.ext fun x => by
    have hx := congrFun h (eι.symm x)
    simp only [μ, Equiv.apply_symm_apply] at hx
    exact hlam hx
  let d : Fin (Fintype.card (Equiv.Perm ι)) → K := fun s => c₁ (eP s) - c₂ (eP s)
  have hd_zero : d = 0 := indexed_monomial_linear_indep μ hμ d (fun u hu => by
    let u' : ι → Kˣ := u ∘ eι.symm
    have hu' : Function.Injective (fun i : ι => (u' i : K)) :=
      fun x₁ x₂ hx => eι.symm.injective (hu hx)
    rw [← sub_eq_zero.mpr (heq u' hu')]
    unfold weylOrbitCombo
    rw [← Finset.sum_sub_distrib, ← eP.sum_comp]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hmon := torusMonomial_equiv eι u' (lam ∘ eP s)
    have hu_eq : u' ∘ eι = u := funext (fun j => by simp [u'])
    rw [hu_eq] at hmon
    change (c₁ (eP s) - c₂ (eP s)) * torusMonomial u ((lam ∘ eP s) ∘ eι) = _
    rw [hmon]
    ring)
  ext σ
  have hs := congrFun hd_zero (eP.symm σ)
  simp only [d, Equiv.apply_symm_apply, Pi.zero_apply] at hs
  exact sub_eq_zero.mp hs

/-- Harish-Chandra uniqueness on $T_{\mathrm{reg}}$ (*Acta Math.* 113, Theorem 2): two
  `OrbitExpansion`s with the same regular parameter and equal `evalChar` on $T_{\mathrm{reg}}$
  are equal. -/
theorem orbitExpansion_unique_on_reg {p q : ℕ} {K : Type*} [Field K] [CharZero K]
    {E₁ E₂ : OrbitExpansion p q K} (hp : E₁.param = E₂.param) (hreg : IsRegularWeight E₁.param)
    (heval : ∀ (u : Fin p ⊕ Fin q → Kˣ) (hu : Function.Injective (fun i => (u i : K))),
      orbitEvalChar E₁ u hu = orbitEvalChar E₂ u hu) : E₁ = E₂ := by
  refine orbitExpansion_ext hp (weylOrbitCombo_unique_on_reg hreg (fun u hu => ?_))
  have hch := heval u hu
  unfold orbitEvalChar at hch
  let uDen : Kˣ := Units.mk0 (sumWeylDen (fun i => (u i : K))) (sumWeylDen_ne_zero_iff.mpr hu)
  have hmul : weylOrbitCombo E₁.param E₁.coeff u * (↑uDen⁻¹ * (uDen : K)) =
      weylOrbitCombo E₂.param E₂.coeff u * (↑uDen⁻¹ * (uDen : K)) := by
    linear_combination congrArg (fun z : K => z * (uDen : K)) hch
  have hcancel : (↑uDen⁻¹ : K) * (uDen : K) = 1 := congrArg Units.val (inv_mul_cancel uDen)
  rw [hcancel, mul_one, mul_one, hp] at hmul
  rw [hp]
  exact hmul

/-- Decreasing Weyl half-sum shift $\rho_i = n - 1 - i$ on `Fin n`. -/
def weylRho (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - (i : ℤ)
private theorem isDominantWeight_weylRho (n : ℕ) : IsDominantWeight (weylRho n) := by
  intro i j hij
  have hlt : (i : ℤ) < (j : ℤ) := Nat.cast_lt.mpr hij
  unfold weylRho
  linarith

/-- In characteristic zero, the Weyl denominator at `weylRho n` is nonzero. -/
theorem weylRho_den_ne_zero (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    ellipticWeylDen (fun i : Fin n => (weylRho n i : K)) ≠ 0 := by
  rw [ellipticWeylDen_ne_zero_iff]
  exact fun i j heq =>
    isRegularWeight_of_dominant (isDominantWeight_weylRho n) (Int.cast_injective heq)

/-- Exact Weyl denominator identity: `fullWeylNum (weylRho n) u = ellipticWeylDen u`. -/
theorem fullWeylNum_weylRho_eq_den {n : ℕ} {K : Type*} [CommRing K] (u : Fin n → Kˣ) :
    fullWeylNum (weylRho n) u = ellipticWeylDen (fun i => (u i : K)) := by
  rw [fullWeylNum_eq_det, ellipticWeylDen_eq_det_vandermonde_rev]
  have hcol : (Matrix.of fun i j : Fin n => ((u i ^ weylRho n j : Kˣ) : K)) =
      (Matrix.vandermonde (fun i : Fin n => (u i : K))).submatrix id Fin.revPerm := by
    ext i j
    have hj : weylRho n j = ((j.rev : ℕ) : ℤ) := by
      simp [weylRho, Fin.val_rev]
      omega
    rw [Matrix.of_apply, hj, zpow_natCast, Units.val_pow_eq_pow_val]
    simp [Matrix.vandermonde]
  have hrow : Matrix.vandermonde ((fun i : Fin n => (u i : K)) ∘ Fin.revPerm) =
      (Matrix.vandermonde (fun i : Fin n => (u i : K))).submatrix Fin.revPerm id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hcol, hrow, ← Matrix.det_transpose ((Matrix.vandermonde _).submatrix id Fin.revPerm)]
  have htr :
      ((Matrix.vandermonde (fun i : Fin n => (u i : K))).submatrix id Fin.revPerm).transpose =
        (Matrix.vandermonde (fun i : Fin n => (u i : K))).transpose.submatrix Fin.revPerm id := rfl
  rw [htr, Matrix.det_permute, Matrix.det_permute, Matrix.det_transpose]

/-- Compact $U(n)$ Weyl character ratio on $T_{\mathrm{reg}}$. -/
def compactUnitaryChar {n : ℕ} {K : Type*} [Field K] (lam : Fin n → ℤ) (u : Fin n → Kˣ)
    (hu : Function.Injective (fun i => (u i : K))) : K :=
  fullWeylNum lam u *
    ↑(Units.mk0 (ellipticWeylDen (fun i => (u i : K))) (ellipticWeylDen_ne_zero_iff.mpr hu))⁻¹

/-- Weyl formal degree / dimension polynomial for compact $U(n)$. -/
def weylDim {n : ℕ} (K : Type*) [Field K] [CharZero K] (lam : Fin n → ℤ) : K :=
  ellipticWeylDen (fun i => (lam i : K)) *
    ↑(Units.mk0 (ellipticWeylDen (fun i => (weylRho n i : K))) (weylRho_den_ne_zero n K))⁻¹

/-- At the trivial parameter `weylRho n`, both `compactUnitaryChar` and `weylDim` equal `1`. -/
theorem compactUnitaryChar_weylRho {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (u : Fin n → Kˣ) (hu : Function.Injective (fun i => (u i : K))) :
    compactUnitaryChar (weylRho n) u hu = 1 ∧ weylDim K (weylRho n) = 1 := by
  refine ⟨?_, congrArg Units.val (mul_inv_cancel (Units.mk0 _ (weylRho_den_ne_zero n K)))⟩
  unfold compactUnitaryChar
  rw [fullWeylNum_weylRho_eq_den]
  exact congrArg Units.val (mul_inv_cancel (Units.mk0 _ (ellipticWeylDen_ne_zero_iff.mpr hu)))

/-- For any dominant weight `lam`, `weylDim K lam` over an ordered field is strictly positive. -/
theorem weylDim_dominant_pos {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {lam : Fin n → ℤ} (hdom : IsDominantWeight lam) :
    0 < weylDim K lam := by
  have hpos_anti : ∀ f : Fin n → ℤ, StrictAnti f →
      0 < ellipticWeylDen (fun i : Fin n => (f i : K)) := fun f hf => by
    unfold ellipticWeylDen
    refine Finset.prod_pos (fun i _ => Finset.prod_pos (fun j hj => ?_))
    exact sub_pos.mpr (Int.cast_lt.mpr (hf (Finset.mem_filter.mp hj).2))
  unfold weylDim
  have hden := hpos_anti (weylRho n) (isDominantWeight_weylRho n)
  let uDen : Kˣ := Units.mk0 (ellipticWeylDen (fun i => (weylRho n i : K)))
    (weylRho_den_ne_zero n K)
  have hinv_pos : 0 < (↑uDen⁻¹ : K) := by
    have hmul : ellipticWeylDen (fun i => (weylRho n i : K)) * (↑uDen⁻¹ : K) = 1 :=
      congrArg Units.val (mul_inv_cancel uDen)
    by_contra hle
    have hprod_nonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hden) (not_lt.mp hle)
    linarith
  exact mul_pos (hpos_anti lam hdom) hinv_pos

/-- Real 1-parameter exponential curve approaching `1` along `weylRho n`. -/
noncomputable def expRhoTorus (n : ℕ) (t : ℝ) (i : Fin n) : ℝˣ :=
  Units.mk0 (Real.exp (t * (weylRho n i : ℝ))) (Real.exp_ne_zero _)

/-- For `t ≠ 0`, `expRhoTorus n t` lies in $T_{\mathrm{reg}}$. -/
theorem expRhoTorus_injective (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (fun i : Fin n => (expRhoTorus n t i : ℝ)) := by
  intro i j heq
  have hmul := Real.exp_injective heq
  exact isRegularWeight_of_dominant (isDominantWeight_weylRho n)
    (Int.cast_injective (mul_left_cancel₀ ht hmul))
private theorem exp_zpow_eq (x : ℝ) (k : ℤ) : (Real.exp x) ^ k = Real.exp (x * (k : ℝ)) := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul, Int.cast_natCast, mul_comm]
  | negSucc m =>
    rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg, Int.cast_negSucc]
    congr 1
    push_cast
    ring
private theorem tendsto_prod_finset {ι α β : Type*} [CommSemiring β] [TopologicalSpace β]
    [ContinuousMul β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a => ∏ i ∈ s, f i a) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
private theorem tendsto_exp_diff_div_t (a b : ℝ) : Filter.Tendsto (fun t : {t : ℝ // t ≠ 0} =>
      (Real.exp (t.1 * a) - Real.exp (t.1 * b)) * t.1⁻¹)
      (Filter.comap Subtype.val (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)) (nhds (a - b)) := by
  have hsl : ∀ c : ℝ, Filter.Tendsto (fun x : ℝ => x⁻¹ * (Real.exp (c * x) - 1))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds c) := fun c => by
    have hcomp := (Real.hasDerivAt_exp (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    simpa [Function.comp_def, smul_eq_mul] using h1
  have hsub : Filter.Tendsto
      (fun x : ℝ => x⁻¹ * (Real.exp (a * x) - 1) - x⁻¹ * (Real.exp (b * x) - 1))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (a - b)) := (hsl a).sub (hsl b)
  have hcomp := hsub.comp (@Filter.tendsto_comap {t : ℝ // t ≠ 0} ℝ Subtype.val
    (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ))
  refine hcomp.congr (fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [mul_comm a t.1, mul_comm b t.1]
  ring

/-- Analytic identity-element limit of `compactUnitaryChar`: as `t → 0` (`t ≠ 0`),
  `compactUnitaryChar lam (expRhoTorus n t)` converges to `weylDim ℝ lam`. -/
theorem tendsto_compactUnitaryChar_id {n : ℕ} (lam : Fin n → ℤ) : Filter.Tendsto
      (fun t : {t : ℝ // t ≠ 0} =>
        compactUnitaryChar lam (expRhoTorus n t.1) (expRhoTorus_injective n t.2))
      (Filter.comap Subtype.val (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)) (nhds (weylDim ℝ lam)) := by
  have hchar_eq : ∀ t : {t : ℝ // t ≠ 0},
      compactUnitaryChar lam (expRhoTorus n t.1) (expRhoTorus_injective n t.2) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          ((Real.exp (t.1 * (lam i : ℝ)) - Real.exp (t.1 * (lam j : ℝ))) * t.1⁻¹) *
            (((Real.exp (t.1 * (weylRho n i : ℝ)) -
              Real.exp (t.1 * (weylRho n j : ℝ))) * t.1⁻¹))⁻¹ := by
    intro t
    unfold compactUnitaryChar
    rw [val_inv_units_mk0]
    let qt : ℝˣ := Units.mk0 (Real.exp t.1) (Real.exp_ne_zero t.1)
    have hexp_eq : expRhoTorus n t.1 = fun i => qt ^ weylRho n i := by
      ext i
      change Real.exp (t.1 * (weylRho n i : ℝ)) = ((qt ^ weylRho n i : ℝˣ) : ℝ)
      rw [Units.val_zpow_eq_zpow_val]
      exact (exp_zpow_eq t.1 (weylRho n i)).symm
    have hlam_val : (fun i : Fin n => ((qt ^ lam i : ℝˣ) : ℝ)) =
        fun i : Fin n => Real.exp (t.1 * (lam i : ℝ)) := by
      ext i
      rw [Units.val_zpow_eq_zpow_val]
      exact exp_zpow_eq t.1 (lam i)
    have hnum : fullWeylNum lam (expRhoTorus n t.1) =
        ellipticWeylDen (fun i : Fin n => Real.exp (t.1 * (lam i : ℝ))) := by
      rw [hexp_eq, fullWeylNum_pow_comm, fullWeylNum_weylRho_eq_den, hlam_val]
    rw [hnum]
    unfold ellipticWeylDen
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hne_den : Real.exp (t.1 * (weylRho n i : ℝ)) -
        Real.exp (t.1 * (weylRho n j : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (fun h => (ne_of_lt hij) (expRhoTorus_injective n t.2 h))
    have ht_ne : t.1 ≠ 0 := t.2
    change (Real.exp (t.1 * (lam i : ℝ)) - Real.exp (t.1 * (lam j : ℝ))) *
        (Real.exp (t.1 * (weylRho n i : ℝ)) - Real.exp (t.1 * (weylRho n j : ℝ)))⁻¹ = _
    field_simp [hne_den, ht_ne]
  have hdim_eq : weylDim ℝ lam =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        ((lam i : ℝ) - (lam j : ℝ)) * ((weylRho n i : ℝ) - (weylRho n j : ℝ))⁻¹ := by
    unfold weylDim
    rw [val_inv_units_mk0]
    unfold ellipticWeylDen
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  rw [Filter.tendsto_congr hchar_eq, hdim_eq]
  refine tendsto_prod_finset Finset.univ (fun i _ => tendsto_prod_finset _ (fun j hj => ?_))
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hrho_ne : (weylRho n i : ℝ) - (weylRho n j : ℝ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Int.cast_lt.mpr (isDominantWeight_weylRho n hij)))
  exact (tendsto_exp_diff_div_t (lam i : ℝ) (lam j : ℝ)).mul
    ((tendsto_exp_diff_div_t (weylRho n i : ℝ) (weylRho n j : ℝ)).inv₀ hrho_ne)

/-! ### Closed ground realizations on $U(2, 2)$, $U(2, 3)$, $U(3)$ and sharpness -/

/-- Closed regular compact-dominant Harish-Chandra parameter $(3, 2, 1, 0)$ for $U(2, 2)$. -/
def weightU22 : Fin 2 ⊕ Fin 2 → ℤ
  | Sum.inl 0 => 3
  | Sum.inl _ => 2
  | Sum.inr 0 => 1
  | Sum.inr _ => 0

/-- Closed regular rational torus point $(2, 3, 4, 5)$ in `ℚˣ` on `Fin 2 ⊕ Fin 2`. -/
def torusU22 : Fin 2 ⊕ Fin 2 → ℚˣ
  | Sum.inl 0 => Units.mk0 2 (by norm_num)
  | Sum.inl _ => Units.mk0 3 (by norm_num)
  | Sum.inr 0 => Units.mk0 4 (by norm_num)
  | Sum.inr _ => Units.mk0 5 (by norm_num)
private theorem torusU22_vals : (torusU22 (Sum.inl 0) : ℚ) = 2 ∧ (torusU22 (Sum.inl 1) : ℚ) = 3 ∧
      (torusU22 (Sum.inr 0) : ℚ) = 4 ∧ (torusU22 (Sum.inr 1) : ℚ) = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Regularity (`Function.Injective`) of `torusU22`. -/
theorem torusU22_injective : Function.Injective (fun i => (torusU22 i : ℚ)) := by
  let v : Fin 2 ⊕ Fin 2 → ℕ
    | Sum.inl 0 => 2
    | Sum.inl _ => 3
    | Sum.inr 0 => 4
    | Sum.inr _ => 5
  have hv : ∀ x : Fin 2 ⊕ Fin 2, (torusU22 x : ℚ) = (v x : ℚ) := fun x => by
    fin_cases x
    · rfl
    · rfl
    · rfl
    · rfl
  have hinj : Function.Injective v := by decide
  intro x y h
  dsimp only at h
  rw [hv x, hv y] at h
  exact hinj (Nat.cast_injective h)

/-- Regularity of `torusU22 ∘ noncompactSwap 0 0`. -/
theorem torusU22_swap_injective :
    Function.Injective (fun i => ((torusU22 ∘ noncompactSwap 0 0) i : ℚ)) :=
  torusU22_injective.comp (noncompactSwap 0 0).injective

/-- Ground holomorphic discrete-series chamber on $U(2, 2)$ (`chamberPerm = 1`). -/
def holoChamberU22 : ChamberParam 2 2 where
  baseWeight := weightU22
  chamberPerm := 1

/-- Ground mixed non-compact discrete-series chamber on $U(2, 2)$ (`noncompactSwap 1 0`). -/
def mixedChamberU22 : ChamberParam 2 2 where
  baseWeight := weightU22
  chamberPerm := noncompactSwap 1 0

/-- Ground `OrbitExpansion` for the holomorphic chamber on $U(2, 2)$ over `ℚ`. -/
def holoExpansionU22 : OrbitExpansion 2 2 ℚ := chamberOrbitExpansion holoChamberU22

/-- Ground `OrbitExpansion` for the 6-element $L$-packet on $U(2, 2)$ over `ℚ`. -/
def packetExpansionU22 : OrbitExpansion 2 2 ℚ := lPacketOrbitExpansion weightU22

/-- Dominant parameter $(4, 2, 0)$ on `Fin 3` for the 8-dimensional adjoint of $U(3)$. -/
def weightU3 : Fin 3 → ℤ := ![4, 2, 0]

/-- Ground $L$-packet cardinality `lPacketCard 2 3 = 10` for $U(2, 3)$. -/
def cardPacketU23 : ℕ := lPacketCard 2 3

/-- Regularity and dominance of `weightU22`, `chamberShiftedWeight mixedChamberU22`,
  and `weightU3`. -/
theorem ground_weights_dominant : IsRegularWeight weightU22 ∧ IsCompactDominant weightU22 ∧
      IsCompactDominant (chamberShiftedWeight mixedChamberU22) ∧
      IsDominantWeight weightU3 := by
  dsimp only [IsRegularWeight, IsCompactDominant, IsDominantWeight,
    chamberShiftedWeight, mixedChamberU22]
  exact ⟨by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
private theorem sumWeylDen_torusU22_eq : sumWeylDen (fun i => (torusU22 i : ℚ)) = 12 := by
  have hcomp : (fun i => (torusU22 i : ℚ)) ∘ (@finSumFinEquiv 2 2).symm = ![2, 3, 4, 5] := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
  unfold sumWeylDen ellipticWeylDen
  rw [hcomp]
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four,
    Fin.prod_univ_four]
  norm_num
private theorem fullWeylNum_fin_two {K : Type*} [CommRing K] (lam : Fin 2 → ℤ) (u : Fin 2 → Kˣ) :
    fullWeylNum lam u = ((u 0 ^ lam 0 : Kˣ) : K) * ((u 1 ^ lam 1 : Kˣ) : K) -
        ((u 0 ^ lam 1 : Kˣ) : K) * ((u 1 ^ lam 0 : Kˣ) : K) := by
  rw [fullWeylNum_eq_det, Matrix.det_fin_two]
  rfl
private theorem holo_eval_torusU22 :
    discreteSeriesChar 2 2 1 weightU22 torusU22 torusU22_injective = 3 := by
  unfold discreteSeriesChar
  rw [val_inv_units_mk0, sumWeylDen_torusU22_eq, compactWeylNum_eq_mul,
    fullWeylNum_fin_two, fullWeylNum_fin_two]
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Units.val_zpow_eq_zpow_val,
    torusU22_vals.1, torusU22_vals.2.1, torusU22_vals.2.2.1, torusU22_vals.2.2.2]
  norm_num [packetSign, weightU22]
private theorem mixed_eval_torusU22 :
    discreteSeriesChar 2 2 (noncompactSwap 1 0) weightU22 torusU22 torusU22_injective =
      -45 / 2 := by
  unfold discreteSeriesChar
  rw [val_inv_units_mk0, sumWeylDen_torusU22_eq, (noncompactSwap_props 1 0).2.1,
    compactWeylNum_eq_mul, fullWeylNum_fin_two, fullWeylNum_fin_two]
  have hw0 : weightU22 (noncompactSwap 1 0 (Sum.inl 0)) = 3 := rfl
  have hw1 : weightU22 (noncompactSwap 1 0 (Sum.inl 1)) = 1 := rfl
  have hw2 : weightU22 (noncompactSwap 1 0 (Sum.inr 0)) = 2 := rfl
  have hw3 : weightU22 (noncompactSwap 1 0 (Sum.inr 1)) = 0 := rfl
  simp only [Function.comp_apply, Units.val_zpow_eq_zpow_val,
    torusU22_vals.1, torusU22_vals.2.1, torusU22_vals.2.2.1, torusU22_vals.2.2.2]
  rw [hw0, hw1, hw2, hw3]
  norm_num [packetSign]
private theorem packet_eval_torusU22 :
    lPacketCharSum 2 2 weightU22 torusU22 torusU22_injective = 1 := by
  rw [lPacketCharSum_eq_fullWeyl, val_inv_units_mk0]
  let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hpull : fullWeylNum weightU22 torusU22 = fullWeylNum (weylRho 4) (torusU22 ∘ e4.symm) := by
    have heq_w : weightU22 = weylRho 4 ∘ e4 := by decide
    rw [heq_w, fullWeylNum_eq_det, fullWeylNum_eq_det]
    have hsub : (Matrix.of fun i j : Fin 2 ⊕ Fin 2 =>
        ((torusU22 i ^ (weylRho 4 ∘ e4) j : ℚˣ) : ℚ)) =
        (Matrix.of fun i j : Fin 4 =>
          (((torusU22 ∘ e4.symm) i ^ weylRho 4 j : ℚˣ) : ℚ)).submatrix e4 e4 := by
      ext i j
      simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [hpull, fullWeylNum_weylRho_eq_den]
  change (packetSign 2 2 : ℚ) * sumWeylDen (fun i => (torusU22 i : ℚ)) *
    (sumWeylDen (fun i => (torusU22 i : ℚ)))⁻¹ = 1
  rw [sumWeylDen_torusU22_eq]
  norm_num [packetSign]

/-- Closed rational evaluation of all fields and character values of `holoChamberU22`
  and `mixedChamberU22` at `torusU22`. -/
theorem ground_u22_chambers_eval : (holoChamberU22).baseWeight (Sum.inl 0) = 3 ∧
      (mixedChamberU22).chamberPerm (Sum.inl 1) = Sum.inr 0 ∧
      chamberEvalChar holoChamberU22 torusU22 torusU22_injective = 3 ∧
      chamberEvalChar mixedChamberU22 torusU22 torusU22_injective = -45 / 2 :=
  ⟨rfl, by decide, holo_eval_torusU22, mixed_eval_torusU22⟩

/-- Closed rational evaluation of all fields and character values of `holoExpansionU22`
  and `packetExpansionU22` at `torusU22`. -/
theorem ground_u22_expansions_eval : (holoExpansionU22).param = weightU22 ∧
      (packetExpansionU22).coeff 1 = 1 ∧
      orbitEvalChar holoExpansionU22 torusU22 torusU22_injective = 3 ∧
      orbitEvalChar packetExpansionU22 torusU22 torusU22_injective = 1 := by
  refine ⟨rfl, by simp [packetExpansionU22, lPacketOrbitExpansion, packetSign], ?_, ?_⟩
  · rw [holoExpansionU22, (chamberOrbitExpansion_eval holoChamberU22 weightU22
      torusU22 torusU22_injective).1]
    exact holo_eval_torusU22
  · rw [packetExpansionU22, (chamberOrbitExpansion_eval holoChamberU22 weightU22
      torusU22 torusU22_injective).2]
    exact packet_eval_torusU22

/-- Closed ground evaluations for $U(2, 3)$ and the $U(3)$ adjoint Weyl dimension `8`. -/
theorem ground_u23_and_u3_eval :
    cardPacketU23 = 10 ∧ packetSign 2 3 = 1 ∧ weylDim ℚ weightU3 = 8 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold weylDim
  rw [val_inv_units_mk0]
  unfold ellipticWeylDen
  simp only [Finset.prod_filter]
  iterate 8 rw [Fin.prod_univ_three]
  norm_num [weightU3, weylRho]

/-- Sharpness (a1): weight collision `lam (Sum.inl i₁) = lam (Sum.inl i₂)` (`i₁ ≠ i₂`)
  annihilates `compactWeylNum lam u`. -/
theorem compactWeylNum_zero_of_inl_eq {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    {i₁ i₂ : Fin p} (hne : i₁ ≠ i₂) (heq : lam (Sum.inl i₁) = lam (Sum.inl i₂)) :
    compactWeylNum lam u = 0 := by
  rw [compactWeylNum_eq_mul, fullWeylNum_eq_det]
  have hdet : (Matrix.of fun i j : Fin p =>
      (((u ∘ Sum.inl) i ^ (lam ∘ Sum.inl) j : Kˣ) : K)).det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
  rw [hdet, zero_mul]

/-- Sharpness (a2): weight collision `lam (Sum.inr j₁) = lam (Sum.inr j₂)` (`j₁ ≠ j₂`)
  annihilates `compactWeylNum lam u`. -/
theorem compactWeylNum_zero_of_inr_eq {p q : ℕ} {K : Type*} [CommRing K]
    (lam : Fin p ⊕ Fin q → ℤ) (u : Fin p ⊕ Fin q → Kˣ)
    {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) (heq : lam (Sum.inr j₁) = lam (Sum.inr j₂)) :
    compactWeylNum lam u = 0 := by
  rw [compactWeylNum_eq_mul, fullWeylNum_eq_det (lam ∘ Sum.inr)]
  have hdet : (Matrix.of fun i j : Fin q =>
      (((u ∘ Sum.inr) i ^ (lam ∘ Sum.inr) j : Kˣ) : K)).det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
  rw [hdet, mul_zero]

/-- Sharpness (b): on $U(2, 2)$, `discreteSeriesChar` jumps from `3` to `36` under
  `noncompactSwap 0 0`, whereas `lPacketCharSum` stays invariant at `1`. -/
theorem discreteSeriesChar_u22_swap_ne :
    discreteSeriesChar 2 2 1 weightU22 (torusU22 ∘ noncompactSwap 0 0)
        torusU22_swap_injective = 36 ∧
      discreteSeriesChar 2 2 1 weightU22 (torusU22 ∘ noncompactSwap 0 0) torusU22_swap_injective ≠
        discreteSeriesChar 2 2 1 weightU22 torusU22 torusU22_injective ∧
      lPacketCharSum 2 2 weightU22 (torusU22 ∘ noncompactSwap 0 0) torusU22_swap_injective =
        lPacketCharSum 2 2 weightU22 torusU22 torusU22_injective := by
  have hswap_eval :
      discreteSeriesChar 2 2 1 weightU22 (torusU22 ∘ noncompactSwap 0 0)
        torusU22_swap_injective = 36 := by
    unfold discreteSeriesChar
    have hden : sumWeylDen (fun i => ((torusU22 ∘ noncompactSwap 0 0) i : ℚ)) = -12 := by
      have hp := sumWeylDen_perm (fun i => (torusU22 i : ℚ)) (noncompactSwap 0 0)
      rw [(noncompactSwap_props 0 0).2.1, sumWeylDen_torusU22_eq] at hp
      simpa [Function.comp_def] using hp
    rw [val_inv_units_mk0, hden, compactWeylNum_eq_mul, fullWeylNum_fin_two, fullWeylNum_fin_two]
    have hu0 : ((torusU22 ∘ noncompactSwap 0 0) (Sum.inl 0) : ℚ) = 4 := rfl
    have hu1 : ((torusU22 ∘ noncompactSwap 0 0) (Sum.inl 1) : ℚ) = 3 := rfl
    have hu2 : ((torusU22 ∘ noncompactSwap 0 0) (Sum.inr 0) : ℚ) = 2 := rfl
    have hu3 : ((torusU22 ∘ noncompactSwap 0 0) (Sum.inr 1) : ℚ) = 5 := rfl
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Units.val_zpow_eq_zpow_val]
    rw [show (torusU22 (noncompactSwap 0 0 (Sum.inl 0)) : ℚ) = 4 from hu0,
      show (torusU22 (noncompactSwap 0 0 (Sum.inl 1)) : ℚ) = 3 from hu1,
      show (torusU22 (noncompactSwap 0 0 (Sum.inr 0)) : ℚ) = 2 from hu2,
      show (torusU22 (noncompactSwap 0 0 (Sum.inr 1)) : ℚ) = 5 from hu3]
    norm_num [packetSign, weightU22]
  refine ⟨hswap_eval, ?_, lPacketCharSum_weyl_inv weightU22 torusU22 (noncompactSwap 0 0)
    torusU22_injective torusU22_swap_injective⟩
  rw [hswap_eval, holo_eval_torusU22]
  norm_num

/-- Sharpness (c): torus collision `u i = u j` (`i ≠ j`) forces `ellipticWeylDen u = 0`. -/
theorem ellipticWeylDen_zero_of_eq {n : ℕ} {K : Type*} [CommRing K]
    (u : Fin n → K) {i j : Fin n} (hne : i ≠ j) (heq : u i = u j) : ellipticWeylDen u = 0 := by
  rw [ellipticWeylDen_eq_det_vandermonde_rev]
  have hrev_ne : i.rev ≠ j.rev := fun h => hne (Fin.rev_injective h)
  exact Matrix.det_zero_of_row_eq hrev_ne (funext fun k => by simp [Matrix.vandermonde, heq])

/-- Sharpness (d): in characteristic `2` (`ZMod 2`), `2! = 0`, `2! * 2! = 0`, and `-1 = 1`. -/
theorem char_two_weyl_collapse : ((2 : ℕ).factorial : ZMod 2) = 0 ∧
      (((2 : ℕ).factorial * (2 : ℕ).factorial : ℕ) : ZMod 2) = 0 ∧
      ((-1 : ℤ) : ZMod 2) = (1 : ZMod 2) :=
  ⟨by decide, by decide, by decide⟩

/-- The elliptic Weyl denominator agrees identically with the regular Cartan eigenvalue
Vandermonde product from the local integrability leaf. -/
@[scoped simp] theorem ellipticWeylDen_eq_eigenVandermonde {n : ℕ} {K : Type*} [CommRing K]
    (u : Fin n → K) : ellipticWeylDen u = CharacterLocalL1.eigenVandermonde u := rfl

/-- On `Fin p ⊕ Fin q`, `sumWeylDen` equals `CharacterLocalL1.eigenVandermonde` transported along
`finSumFinEquiv.symm`. -/
theorem sumWeylDen_eq_eigenVandermonde {p q : ℕ} {K : Type*} [CommRing K]
    (u : Fin p ⊕ Fin q → K) :
    sumWeylDen u = CharacterLocalL1.eigenVandermonde (u ∘ finSumFinEquiv.symm) := rfl

/-- Multiplying Harish-Chandra's discrete-series character on $T_{\mathrm{reg}}$ by the Cartan
Vandermonde factor cancels the singular denominator and recovers the alternating numerator. -/
theorem vandermonde_mul_discreteSeriesChar {p q : ℕ} {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin p ⊕ Fin q)) (lam : Fin p ⊕ Fin q → ℤ)
    (u : Fin p ⊕ Fin q → Kˣ) (hu : Function.Injective (fun i => (u i : K))) :
    CharacterLocalL1.eigenVandermonde ((fun i => (u i : K)) ∘ finSumFinEquiv.symm) *
        discreteSeriesChar p q σ lam u hu =
      (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
        compactWeylNum (lam ∘ σ) u := by
  have hden : sumWeylDen (fun i => (u i : K)) ≠ 0 := sumWeylDen_ne_zero_iff.mpr hu
  unfold discreteSeriesChar
  rw [← sumWeylDen_eq_eigenVandermonde, val_inv_units_mk0 _ hden]
  calc
    sumWeylDen (fun i => (u i : K)) *
        ((packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
          compactWeylNum (lam ∘ σ) u * (sumWeylDen (fun i => (u i : K)))⁻¹)
      = (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
          compactWeylNum (lam ∘ σ) u *
          (sumWeylDen (fun i => (u i : K)) * (sumWeylDen (fun i => (u i : K)))⁻¹) := by ring
    _ = (packetSign p q : K) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
          compactWeylNum (lam ∘ σ) u := by rw [mul_inv_cancel₀ hden, mul_one]

/-- Ground Vandermonde-cleared discrete-series evaluation on $U(2, 2)$ over $\mathbb{Q}$. -/
def vandermondeClearU22 : ℚ :=
  CharacterLocalL1.eigenVandermonde ((fun i => (torusU22 i : ℚ)) ∘ finSumFinEquiv.symm) *
    discreteSeriesChar 2 2 1 weightU22 torusU22 torusU22_injective

/-- Ground verification that `vandermondeClearU22` recovers `compactWeylNum weightU22 torusU22`. -/
theorem vandermondeClearU22_eval :
    vandermondeClearU22 = compactWeylNum weightU22 torusU22 := by
  unfold vandermondeClearU22
  rw [vandermonde_mul_discreteSeriesChar]
  simp [packetSign]

end RepresentationTheory.RealReductive.EllipticWeylFormula
