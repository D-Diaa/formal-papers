module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.LocalSiegelSeries
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.PrimitiveFrameCount
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Local Hermitian Siegel Series, Norm Gauss Sums, and Kitaoka–Shimura Representation Densities

This module develops the local non-archimedean Hermitian Siegel series $b_v(B; T)$ over an
unramified quadratic étale algebra $E/F$ (both split and inert) over a local discrete valuation
ring $\mathcal{O}_F$ with uniformizer $\varpi$ and finite residue field of cardinality $q$:

* **Unramified additive characters** (`UnramifiedAddChar`, `UnramifiedAddChar.quotChar`,
  `UnramifiedAddChar.sum_quotO_eq_ite`, `UnramifiedAddChar.sum_quotO_units_eq`).
* **Quotient norm, Hermitian trace pairing, and dual-lattice indicator** (`QuotOE.normQuot`,
  `hermQuotTrace`, `UnramifiedAddChar.hermQuotPair`, `UnramifiedAddChar.hermQuotPairNeg`,
  `sum_hermQuotPair_eq_ite`, `dualLatticeIndicator`, `dualLatticeIndicator_eq_ite`).
* **Local Hermitian Siegel series** (`denomExp_le_implies_pow_smul_integral`, `truncSiegelSeries`,
  `siegelCoeffInt`, `localSiegelSeries`, `localSiegelSeries_eq_zero_of_not_dualIntegral`,
  `localSiegelSeries_conj_gl`, `summable_siegelCoeffInt`, `tendsto_truncSiegelSeries`).
* **Exact norm Gauss sums** (`normGaussSum_quotOE`, `hermMatrixGaussSum`) in both split and inert
  cases, valid in all residue characteristics including `2`.
* **Exact Kitaoka–Shimura representation-density identity** (`repCount`, `repDensity`,
  `repDensity_eq_truncSiegelSeries`, `tendsto_repDensity_localSiegelSeries`).

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

section LocalHermitianSiegel

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-! ### Section 1: Unramified Additive Characters and Quotient Character Sums -/

/-- An unramified additive character of `F` of conductor `O` (trivial on `O` and nontrivial on
`ϖ⁻¹ O`). -/
structure UnramifiedAddChar (U : UnramifiedQuadEtale O F O_E E) where
  /-- Underlying additive character `F → ℂ`. -/
  toAddChar : AddChar F ℂ
  /-- Triviality on `O`. -/
  trivial_on_O : ∀ a : O, toAddChar (algebraMap O F a) = 1
  /-- Nontriviality on `ϖ⁻¹ O`. -/
  nontrivial_on_inv_varpi :
    ∃ a : O, toAddChar (algebraMap O F a / algebraMap O F U.ϖ) ≠ 1

variable {U : UnramifiedQuadEtale O F O_E E}

private theorem quotO_mk_surj (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Surjective (QuotO.mk U e) := Ideal.Quotient.mk_surjective

private theorem quotOE_mk_surj (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Surjective (QuotOE.mk U e) := Ideal.Quotient.mk_surjective

private theorem isHermitian_map_quotOE (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) : (B.map (QuotOE.mk U e)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp only [Matrix.map_apply, QuotOE.mk_star, hB.apply]

private theorem isHermitian_conj_mat {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {B : Matrix (Fin n) (Fin n) R} (hB : B.IsHermitian) :
    (Aᴴ * B * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]

private theorem gl_conj_cancel_left {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (g : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    g.invᴴ * (g.valᴴ * M * g.val) * g.inv = M := by
  calc g.invᴴ * (g.valᴴ * M * g.val) * g.inv
      = (g.invᴴ * g.valᴴ) * M * (g.val * g.inv) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [← Matrix.conjTranspose_mul, g.val_inv, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]

private theorem alg_varpi_ne_zero (U : UnramifiedQuadEtale O F O_E E) : algebraMap O F U.ϖ ≠ 0 :=
  (FaithfulSMul.algebraMap_injective O F).ne_iff' (map_zero _) |>.mpr U.hϖ.ne_zero

private theorem alg_pow_varpi_ne_zero (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    algebraMap O F (U.ϖ ^ e) ≠ 0 := by
  rw [map_pow]; exact pow_ne_zero e (alg_varpi_ne_zero U)

private theorem mul_pow_varpi_cancel_E (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) {x y : E}
    (h : algebraMap O E (U.ϖ ^ k) * x = algebraMap O E (U.ϖ ^ k) * y) : x = y := by
  simpa only [IsScalarTower.algebraMap_apply O F E, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (alg_pow_varpi_ne_zero U k), map_one, one_mul] using
    congrArg (algebraMap F E (algebraMap O F (U.ϖ ^ k))⁻¹ * ·) h

private theorem isHermitian_of_pow_smul_eq (U : UnramifiedQuadEtale O F O_E E) {n e : ℕ}
    {A : Matrix (Fin n) (Fin n) O_E} {B : Matrix (Fin n) (Fin n) E} (hB : B.IsHermitian)
    (h : A.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e) • B) : A.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ U.algebraMap_OE_E_inj (by
    have hij := congrFun (congrFun h j) i; have hji := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij hji
    rw [U.star_algebraMap_OE_E, hij, hji, star_mul, U.star_algebraMap_O_E, hB.apply i j, mul_comm])

private theorem exists_pow_varpi_mul_mem_O (U : UnramifiedQuadEtale O F O_E E) (x : F) :
    ∃ (e : ℕ) (b : O), algebraMap O F b = algebraMap O F (U.ϖ ^ e) * x := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  · obtain ⟨m, u, rfl⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := O) U.hϖ hx
    refine ⟨(-m).toNat, (u : O) * U.ϖ ^ (m + (-m).toNat).toNat, ?_⟩
    simp only [Units.smul_def, Algebra.smul_def, map_mul, map_pow]
    rw [mul_left_comm, ← zpow_natCast (algebraMap O F U.ϖ) (-m).toNat,
      ← zpow_add₀ (alg_varpi_ne_zero U), ← zpow_natCast]; congr 2; omega

private theorem addChar_map_sum {G ι : Type*} [AddCommMonoid G] (χ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem addChar_sum_eq_zero_of_ne_one {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) {g₀ : G} (hg₀ : χ g₀ ≠ 1) : ∑ g : G, χ g = 0 := by
  have hshift : χ g₀ * ∑ g : G, χ g = ∑ g : G, χ g := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft g₀) _ _ fun g ↦ (AddChar.map_add_eq_mul χ g₀ g).symm
  exact (mul_eq_zero.mp (by linear_combination hshift : (χ g₀ - 1) * ∑ g : G, χ g = 0)).resolve_left
    (sub_ne_zero.mpr hg₀)

private theorem sum_comp_const_fiber {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (c : ℕ) (hc : ∀ b, Nat.card { a : α // f a = b } = c) (φ : β → ℂ) :
    ∑ a : α, φ (f a) = (c : ℂ) * ∑ b : β, φ b := by
  classical
  rw [Finset.mul_sum]
  let e : α ≃ Σ b : β, { a : α // f a = b } :=
    ⟨fun a ↦ ⟨f a, ⟨a, rfl⟩⟩, fun ⟨_, ⟨a, _⟩⟩ ↦ a, fun _ ↦ rfl, fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl⟩
  rw [Fintype.sum_equiv e (fun a ↦ φ (f a)) (fun p ↦ φ p.1) (fun _ ↦ rfl), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hc b]

private theorem sum_comp_surj_add {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (φ : H → ℂ) :
    ∑ g : G, φ (f g) = (Nat.card f.ker : ℂ) * ∑ h : H, φ h :=
  sum_comp_const_fiber f (Nat.card f.ker) (fun h ↦ by
    rcases hf h with ⟨g₀, rfl⟩
    exact Nat.card_congr ⟨fun ⟨g, hg⟩ ↦ ⟨g - g₀, by simp [AddMonoidHom.mem_ker, hg]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + g₀, by simp [AddMonoidHom.mem_ker.mp hk]⟩,
      fun _ ↦ Subtype.ext (sub_add_cancel _ _), fun _ ↦ Subtype.ext (add_sub_cancel_right _ _)⟩) φ

private theorem sum_comp_surj_mul {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (φ : H → ℂ) :
    ∑ g : G, φ (f g) = (Nat.card f.ker : ℂ) * ∑ h : H, φ h :=
  sum_comp_const_fiber f (Nat.card f.ker) (fun h ↦ by
    rcases hf h with ⟨g₀, rfl⟩
    exact Nat.card_congr ⟨fun ⟨g, hg⟩ ↦ ⟨g * g₀⁻¹, by simp [MonoidHom.mem_ker, hg]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k * g₀, by simp [MonoidHom.mem_ker.mp hk]⟩,
      fun _ ↦ Subtype.ext (inv_mul_cancel_right _ _),
      fun _ ↦ Subtype.ext (mul_inv_cancel_right _ _)⟩) φ

private theorem sum_filter_isUnit_eq_units {R : Type*} [Monoid R] [Fintype R] [Fintype Rˣ]
    [DecidablePred fun x : R ↦ IsUnit x] (φ : R → ℂ) :
    ∑ x ∈ Finset.univ.filter (fun x : R ↦ IsUnit x), φ x = ∑ u : Rˣ, φ (u : R) := by
  symm; exact Finset.sum_nbij (fun u : Rˣ ↦ (u : R))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩) (fun _ _ _ _ h ↦ Units.ext h)
    (fun _ hx ↦ by
      rcases (Finset.mem_filter.mp hx).2 with ⟨u, rfl⟩; exact ⟨u, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem isUnit_dvr_quot_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (m : ℕ) (a : R) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) a) ↔ ¬ π ∣ a := by
  refine ⟨fun ⟨u, hu⟩ hdvd ↦ ?_, fun hndvd ↦ (by
    by_contra hnu; exact hndvd (Ideal.mem_span_singleton.mp
      (hπ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu)) : IsUnit a).map _⟩
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ Ideal.span {π ^ (m + 1)})ˣ).val
  have hmul : Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (a * d) =
      Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) 1 := by
    rw [map_mul, ← hu, hd, Units.mul_inv, map_one]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmul) with ⟨r, hr⟩
  exact hπ.not_isUnit (isUnit_of_dvd_one (by
    simpa using dvd_sub (dvd_mul_of_dvd_left hdvd d)
      (dvd_trans (dvd_pow_self π (Nat.succ_ne_zero m)) ⟨r, hr⟩)))

private theorem card_units_dvr_quot_one {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) [Finite (R ⧸ Ideal.span {π ^ 1})] :
    Nat.card (R ⧸ Ideal.span {π ^ 1})ˣ = Nat.card (R ⧸ Ideal.span {π ^ 1}) - 1 := by
  classical
  let _ := Fintype.ofFinite (R ⧸ Ideal.span {π ^ 1})
  have hiu : ∀ z : R ⧸ Ideal.span {π ^ 1}, IsUnit z ↔ z ≠ 0 := fun z ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [isUnit_dvr_quot_iff hπ 0 a, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      pow_one]
  have e : (R ⧸ Ideal.span {π ^ 1})ˣ ≃ { z : R ⧸ Ideal.span {π ^ 1} // z ≠ 0 } :=
    ⟨fun u ↦ ⟨u, (hiu u).mp u.isUnit⟩, fun x ↦ ((hiu x.1).mpr x.2).unit,
     fun _ ↦ Units.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.card_eq_fintype_card]

private def quotOEmbed (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (y : QuotO U e) :
    QuotO U (e + 1) :=
  Quotient.liftOn' y (fun a ↦ QuotO.mk U (e + 1) (U.ϖ * a)) fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
    exact Ideal.Quotient.eq.mpr
      (Ideal.mem_span_singleton.mpr ⟨c, by rw [← mul_sub, hc, pow_succ']; ring⟩)

private theorem quotOEmbed_injective (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Injective (quotOEmbed U e) := fun x y h ↦
  Quotient.inductionOn₂' x y (fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab) with ⟨c, hc⟩
    rw [← mul_sub, pow_succ', mul_assoc] at hc
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨c, mul_left_cancel₀ U.hϖ.ne_zero hc⟩)) h

private theorem not_isUnit_quotO_succ_iff (U : UnramifiedQuadEtale O F O_E E) (m : ℕ)
    (x : QuotO U (m + 1)) : ¬ IsUnit x ↔ x ∈ Set.range (quotOEmbed U m) := by
  obtain ⟨a, rfl⟩ := quotO_mk_surj U (m + 1) x
  have hiu : ¬ IsUnit (QuotO.mk U (m + 1) a) ↔ U.ϖ ∣ a := by
    change ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {U.ϖ ^ (m + 1)}) a) ↔ U.ϖ ∣ a
    simpa only [not_not] using (isUnit_dvr_quot_iff U.hϖ m a).not
  rw [hiu]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨QuotO.mk U m b, by change QuotO.mk U (m + 1) (U.ϖ * b) = _; rw [hb]⟩,
    fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := quotO_mk_surj U m y
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy.symm) with ⟨c, hc⟩
  simpa using dvd_add (dvd_trans (dvd_pow_self U.ϖ (Nat.succ_ne_zero m)) ⟨c, hc⟩)
    (dvd_mul_right U.ϖ b)

namespace UnramifiedAddChar

@[simp] theorem toAddChar_algebraMap (ψ : UnramifiedAddChar U) (a : O) :
    ψ.toAddChar (algebraMap O F a) = 1 := ψ.trivial_on_O a

@[simp] theorem toAddChar_add_algebraMap (ψ : UnramifiedAddChar U) (x : F) (a : O) :
    ψ.toAddChar (x + algebraMap O F a) = ψ.toAddChar x := by
  rw [AddChar.map_add_eq_mul, ψ.trivial_on_O, mul_one]

@[simp] theorem toAddChar_sub_algebraMap (ψ : UnramifiedAddChar U) (x : F) (a : O) :
    ψ.toAddChar (x - algebraMap O F a) = ψ.toAddChar x := by
  rw [sub_eq_add_neg, ← map_neg, toAddChar_add_algebraMap]

/-- Every value of an unramified additive character is a root of unity of order dividing `q^e`. -/
theorem isRootOfUnity_toAddChar (ψ : UnramifiedAddChar U) (x : F) :
    ∃ m : ℕ, 0 < m ∧ ψ.toAddChar x ^ m = 1 := by
  obtain ⟨e, b, hb⟩ := exists_pow_varpi_mul_mem_O U x
  let m : ℕ := Nat.card (QuotO U e)
  have hmb : QuotO.mk U e (m • b) = 0 := by
    rw [map_nsmul]; rcases addOrderOf_dvd_natCard (QuotO.mk U e b) with ⟨k, hk⟩
    dsimp only [m]; rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmb) with ⟨c, hc⟩
  have hmx : m • x = algebraMap O F c := mul_left_cancel₀ (alg_pow_varpi_ne_zero U e) (by
    rw [← map_mul, ← hc, map_nsmul, hb, nsmul_eq_mul, nsmul_eq_mul]; ring)
  exact ⟨m, by rw [show m = U.resCard ^ e from QuotO.card U e]; exact pow_pos U.resCard_pos e,
    by rw [← AddChar.map_nsmul_eq_pow, hmx, ψ.trivial_on_O]⟩

@[simp] theorem norm_toAddChar (ψ : UnramifiedAddChar U) (x : F) : ‖ψ.toAddChar x‖ = 1 := by
  rcases ψ.isRootOfUnity_toAddChar x with ⟨m, hm, hpow⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp (by rw [← norm_pow, hpow, norm_one])

theorem toAddChar_neg_eq_star (ψ : UnramifiedAddChar U) (x : F) :
    ψ.toAddChar (-x) = star (ψ.toAddChar x) := by
  have hstar : star (ψ.toAddChar x) * ψ.toAddChar x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ψ.norm_toAddChar]; simp
  have hneg : ψ.toAddChar (-x) * ψ.toAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ (fun h0 ↦ by have := ψ.norm_toAddChar x; simp [h0] at this)
    (hneg.trans hstar.symm)

/-- Level-`e` descended additive character `QuotO U e → ℂ` mapping `a mod ϖ^e ↦ ψ(a / ϖ^e)`. -/
noncomputable def quotChar (ψ : UnramifiedAddChar U) (e : ℕ) : AddChar (QuotO U e) ℂ where
  toFun y := Quotient.liftOn' y (fun a ↦ ψ.toAddChar (algebraMap O F a / algebraMap O F (U.ϖ ^ e)))
    fun a b hab ↦ by
      rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
      have hdiv : algebraMap O F a / algebraMap O F (U.ϖ ^ e) =
          algebraMap O F b / algebraMap O F (U.ϖ ^ e) + algebraMap O F c := by
        rw [eq_add_of_sub_eq' hc, map_add, map_mul, add_div,
          mul_div_cancel_left₀ _ (alg_pow_varpi_ne_zero U e), add_comm]
      rw [hdiv, ψ.toAddChar_add_algebraMap]
  map_zero_eq_one' := by
    change ψ.toAddChar (algebraMap O F 0 / algebraMap O F (U.ϖ ^ e)) = 1; simp
  map_add_eq_mul' x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change ψ.toAddChar (algebraMap O F (a + b) / algebraMap O F (U.ϖ ^ e)) =
      ψ.toAddChar (algebraMap O F a / algebraMap O F (U.ϖ ^ e)) *
        ψ.toAddChar (algebraMap O F b / algebraMap O F (U.ϖ ^ e))
    rw [map_add, add_div, AddChar.map_add_eq_mul]

@[simp] theorem quotChar_mk (ψ : UnramifiedAddChar U) (e : ℕ) (a : O) :
    ψ.quotChar e (QuotO.mk U e a) = ψ.toAddChar (algebraMap O F a / algebraMap O F (U.ϖ ^ e)) := by
  rfl

theorem norm_quotChar (ψ : UnramifiedAddChar U) (e : ℕ) (x : QuotO U e) :
    ‖ψ.quotChar e x‖ = 1 := by
  obtain ⟨a, rfl⟩ := quotO_mk_surj U e x; rw [quotChar_mk, norm_toAddChar]

/-- Non-degeneracy of the pairing `(a, x) ↦ ψ_e(a x)` on `QuotO U e`. -/
theorem exists_quotChar_mul_ne_one (ψ : UnramifiedAddChar U) (e : ℕ) {a : O}
    (ha : ¬ U.ϖ ^ e ∣ a) : ∃ x : QuotO U e, ψ.quotChar e (QuotO.mk U e a * x) ≠ 1 := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero _)
  have he : 1 ≤ e := by by_contra h0; exact ha (by simp [show e = 0 by omega])
  have hlt : valO U a < e := by
    by_contra hge; exact ha ((pow_varpi_dvd_iff_le_valO U ha0 e).mpr (Nat.le_of_not_lt hge))
  obtain ⟨k, u, hau⟩ := exists_unit_mul_pow_varpi U ha0
  have hk : k = valO U a := ((valO_eq_iff U ha0 k).mpr ⟨u, hau⟩).symm
  rcases ψ.nontrivial_on_inv_varpi with ⟨b₀, hb₀⟩
  refine ⟨QuotO.mk U e (((u⁻¹ : Oˣ) : O) * U.ϖ ^ (e - 1 - k) * b₀), ?_⟩
  rw [← map_mul, quotChar_mk, show a * (((u⁻¹ : Oˣ) : O) * U.ϖ ^ (e - 1 - k) * b₀) =
      U.ϖ ^ (e - 1) * b₀ by
    rw [hau]; calc (u : O) * U.ϖ ^ k * (((u⁻¹ : Oˣ) : O) * U.ϖ ^ (e - 1 - k) * b₀)
        = ((u : O) * ((u⁻¹ : Oˣ) : O)) * (U.ϖ ^ k * U.ϖ ^ (e - 1 - k)) * b₀ := by ring
      _ = U.ϖ ^ (e - 1) * b₀ := by
          rw [Units.mul_inv, one_mul, ← pow_add, show k + (e - 1 - k) = e - 1 by omega],
    show U.ϖ ^ e = U.ϖ ^ (e - 1) * U.ϖ by rw [← pow_succ, Nat.sub_add_cancel he],
    map_mul, map_mul, mul_div_mul_left _ _ (alg_pow_varpi_ne_zero U (e - 1))]; exact hb₀

/-- Full character orthogonality on `QuotO U e`. -/
theorem sum_quotO_eq_ite (ψ : UnramifiedAddChar U) (e : ℕ) (a : O) [Decidable (U.ϖ ^ e ∣ a)] :
    ∑ᶠ x : QuotO U e, ψ.quotChar e (QuotO.mk U e a * x) =
      if U.ϖ ^ e ∣ a then (U.resCard : ℂ) ^ e else 0 := by
  let _ := Fintype.ofFinite (QuotO U e); rw [finsum_eq_sum_of_fintype]
  split_ifs with hdvd
  · have h0 : QuotO.mk U e a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    simp only [h0, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, QuotO.card, Nat.cast_pow]
  · obtain ⟨x₀, hx₀⟩ := ψ.exists_quotChar_mul_ne_one e hdvd
    exact addChar_sum_eq_zero_of_ne_one
      (⟨fun x ↦ ψ.quotChar e (QuotO.mk U e a * x), by simp,
        fun x y ↦ by rw [mul_add, AddChar.map_add_eq_mul]⟩ : AddChar (QuotO U e) ℂ) hx₀

/-- Exact unit-shell character sum on `(QuotO U m)ˣ` for `m ≥ 1`: `-1` if `m = 1` and `0` if
`m ≥ 2`. -/
theorem sum_quotO_units_eq (ψ : UnramifiedAddChar U) {m : ℕ} (hm : 1 ≤ m) :
    ∑ᶠ u : (QuotO U m)ˣ, ψ.quotChar m (u : QuotO U m) = if m = 1 then -1 else 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let _ := Fintype.ofFinite (QuotO U (m + 1)); let _ := Fintype.ofFinite (QuotO U (m + 1))ˣ
  let _ := Fintype.ofFinite (QuotO U m); rw [finsum_eq_sum_of_fintype]
  have hndvd : ∀ k : ℕ, ¬ U.ϖ ^ (k + 1) ∣ (1 : O) := fun k hd ↦
    U.hϖ.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self U.ϖ (Nat.succ_ne_zero k)) hd))
  have hsum_all : ∑ x : QuotO U (m + 1), ψ.quotChar (m + 1) x = 0 := by
    have h := ψ.sum_quotO_eq_ite (m + 1) 1
    rw [finsum_eq_sum_of_fintype] at h; simpa [hndvd m] using h
  have hpart2 : ∑ x ∈ Finset.univ.filter (fun x : QuotO U (m + 1) ↦ ¬ IsUnit x),
      ψ.quotChar (m + 1) x = ∑ y : QuotO U m, ψ.quotChar m y := by
    symm; exact Finset.sum_nbij (quotOEmbed U m)
      (fun y _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (not_isUnit_quotO_succ_iff U m _).mpr ⟨y, rfl⟩⟩)
      (fun _ _ _ _ h ↦ quotOEmbed_injective U m h)
      (fun x hx ↦ by
        rcases (not_isUnit_quotO_succ_iff U m x).mp (Finset.mem_filter.mp hx).2 with ⟨y, rfl⟩
        exact ⟨y, Finset.mem_univ _, rfl⟩)
      (fun y _ ↦ by
        obtain ⟨a, rfl⟩ := quotO_mk_surj U m y
        change ψ.quotChar m (QuotO.mk U m a) = ψ.quotChar (m + 1) (QuotO.mk U (m + 1) (U.ϖ * a))
        rw [quotChar_mk, quotChar_mk, pow_succ', map_mul, map_mul,
          mul_div_mul_left _ _ (alg_varpi_ne_zero U)])
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (QuotO U (m + 1)))
    (fun x ↦ IsUnit x) (fun x ↦ ψ.quotChar (m + 1) x)
  rw [sum_filter_isUnit_eq_units, hpart2, hsum_all] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit]
  have hprev := ψ.sum_quotO_eq_ite m 1; rw [finsum_eq_sum_of_fintype] at hprev
  rw [show ∑ y : QuotO U m, ψ.quotChar m y =
    if U.ϖ ^ m ∣ (1 : O) then (U.resCard : ℂ) ^ m else 0 by simpa using hprev]
  cases m with | zero => simp | succ m' => simp [hndvd m']

end UnramifiedAddChar

/-! ### Section 2: Quotient Norm, Hermitian Trace Pairing, and Dual-Lattice Indicator -/

/-- Norm monoid homomorphism `QuotOE U e →* QuotO U e` induced by `U.quadNormInt`. -/
def QuotOE.normQuot (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : QuotOE U e →* QuotO U e where
  toFun y := Quotient.liftOn' y (fun a ↦ QuotO.mk U e (U.quadNormInt a)) fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
    have h1 : algebraMap O O_E (U.quadNormInt a - U.quadNormInt b) =
        algebraMap O O_E (U.ϖ ^ e) *
          (b * star c + star b * c + algebraMap O O_E (U.ϖ ^ e) * (c * star c)) := by
      rw [map_sub, U.algebraMap_O_OE_quadNormInt, U.algebraMap_O_OE_quadNormInt,
        eq_add_of_sub_eq' hc, star_add, star_mul, U.star_algebraMap_O_OE]; ring
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ((U.algebraMap_mem_span_pow_iff e _).1 (Ideal.mem_span_singleton.mpr ⟨_, h1⟩)))
  map_one' := by change QuotO.mk U e (U.quadNormInt 1) = 1; simp
  map_mul' x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change QuotO.mk U e (U.quadNormInt (a * b)) =
      QuotO.mk U e (U.quadNormInt a) * QuotO.mk U e (U.quadNormInt b)
    rw [map_mul, map_mul]

@[simp] theorem QuotOE.normQuot_mk (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (a : O_E) :
    QuotOE.normQuot U e (QuotOE.mk U e a) = QuotO.mk U e (U.quadNormInt a) := by
  rfl

@[simp] theorem QuotOE.ofQuotO_normQuot (U : UnramifiedQuadEtale O F O_E E) (e : ℕ)
    (z : QuotOE U e) : QuotOE.ofQuotO U e (QuotOE.normQuot U e z) = z * star z := by
  obtain ⟨a, rfl⟩ := quotOE_mk_surj U e z
  rw [QuotOE.normQuot_mk, QuotOE.ofQuotO_mk, U.algebraMap_O_OE_quadNormInt, map_mul, QuotOE.mk_star]

@[simp] theorem QuotOE.normQuot_star (U : UnramifiedQuadEtale O F O_E E) (e : ℕ)
    (z : QuotOE U e) : QuotOE.normQuot U e (star z) = QuotOE.normQuot U e z :=
  QuotOE.ofQuotO_injective U e (by simp [mul_comm])

/-- Canonical `QuotO U e`-valued trace pairing of two matrices over `QuotOE U e`. -/
noncomputable def hermQuotTrace (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (QuotOE U e)) : QuotO U e := by
  classical
  exact if h : ∃ t : QuotO U e, QuotOE.ofQuotO U e t = Matrix.trace (A * B) then h.choose else 0

theorem ofQuotO_hermQuotTrace (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuotOE U e)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    QuotOE.ofQuotO U e (hermQuotTrace U A B) = Matrix.trace (A * B) := by
  classical
  have hex : ∃ t : QuotO U e, QuotOE.ofQuotO U e t = Matrix.trace (A * B) :=
    (QuotOE.star_eq_self_iff U e _).mp (star_trace_mul_of_isHermitian hA hB)
  dsimp only [hermQuotTrace]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec

theorem hermQuotTrace_comm (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuotOE U e)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermQuotTrace U A B = hermQuotTrace U B A := QuotOE.ofQuotO_injective U e (by
  rw [ofQuotO_hermQuotTrace U hA hB, ofQuotO_hermQuotTrace U hB hA, Matrix.trace_mul_comm])

private theorem hermQuotTrace_zero_left (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {B : Matrix (Fin n) (Fin n) (QuotOE U e)} (hB : B.IsHermitian) : hermQuotTrace U 0 B = 0 :=
  QuotOE.ofQuotO_injective U e (by rw [ofQuotO_hermQuotTrace U Matrix.isHermitian_zero hB]; simp)

private theorem hermQuotTrace_zero_right (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {A : Matrix (Fin n) (Fin n) (QuotOE U e)} (hA : A.IsHermitian) : hermQuotTrace U A 0 = 0 :=
  QuotOE.ofQuotO_injective U e (by rw [ofQuotO_hermQuotTrace U hA Matrix.isHermitian_zero]; simp)

private theorem hermQuotTrace_add_right (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {A B₁ B₂ : Matrix (Fin n) (Fin n) (QuotOE U e)}
    (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) :
    hermQuotTrace U A (B₁ + B₂) = hermQuotTrace U A B₁ + hermQuotTrace U A B₂ :=
  QuotOE.ofQuotO_injective U e (by
    rw [map_add, ofQuotO_hermQuotTrace U hA (hB₁.add hB₂), ofQuotO_hermQuotTrace U hA hB₁,
      ofQuotO_hermQuotTrace U hA hB₂, Matrix.mul_add, Matrix.trace_add])

private theorem hermQuotTrace_neg_left (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuotOE U e)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermQuotTrace U (-A) B = -hermQuotTrace U A B := QuotOE.ofQuotO_injective U e (by
  rw [map_neg, ofQuotO_hermQuotTrace U hA.neg hB, ofQuotO_hermQuotTrace U hA hB,
    Matrix.neg_mul, Matrix.trace_neg])

private theorem hermQuotTrace_sub_left (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {A₁ A₂ B : Matrix (Fin n) (Fin n) (QuotOE U e)}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB : B.IsHermitian) :
    hermQuotTrace U (A₁ - A₂) B = hermQuotTrace U A₁ B - hermQuotTrace U A₂ B :=
  QuotOE.ofQuotO_injective U e (by
    rw [map_sub, ofQuotO_hermQuotTrace U (hA₁.sub hA₂) hB, ofQuotO_hermQuotTrace U hA₁ hB,
      ofQuotO_hermQuotTrace U hA₂ hB, Matrix.sub_mul, Matrix.trace_sub])

theorem hermQuotTrace_conj_gl (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (g : GL (Fin n) (QuotOE U e)) {A B : Matrix (Fin n) (Fin n) (QuotOE U e)}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermQuotTrace U (g.valᴴ * A * g.val) B = hermQuotTrace U A (g.val * B * g.valᴴ) := by
  have hBg : (g.val * B * g.valᴴ).IsHermitian := by
    simpa [Matrix.conjTranspose_conjTranspose] using isHermitian_conj_mat g.valᴴ hB
  apply QuotOE.ofQuotO_injective U e
  rw [ofQuotO_hermQuotTrace U (isHermitian_conj_mat g.val hA) hB, ofQuotO_hermQuotTrace U hA hBg,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm g.valᴴ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc A]

private theorem hermQuotTrace_gram_diagonal (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    (X : Matrix (Fin k) (Fin n) (QuotOE U e)) (d : Fin n → QuotO U e) :
    hermQuotTrace U (Xᴴ * X) (Matrix.diagonal fun i ↦ QuotOE.ofQuotO U e (d i)) =
      ∑ i : Fin n, ∑ j : Fin k, d i * QuotOE.normQuot U e (X j i) := by
  have hD : (Matrix.diagonal fun i ↦ QuotOE.ofQuotO U e (d i)).IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by
      simp only [Matrix.diagonal_apply]; by_cases hij : j = i
      · subst hij; simp only [↓reduceIte]; exact (QuotOE.star_eq_self_iff U e _).mpr ⟨d j, rfl⟩
      · simp [hij, Ne.symm hij]
  apply QuotOE.ofQuotO_injective U e
  rw [ofQuotO_hermQuotTrace U (Matrix.isHermitian_conjTranspose_mul_self X) hD]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, map_sum, map_mul,
    QuotOE.ofQuotO_normQuot]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hl ↦ by simp [hl]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additive pairing character `(B, R) ↦ ψ_e(Tr(B R))` for integral `B` and `R ∈ HermQuot U e n`. -/
noncomputable def UnramifiedAddChar.hermQuotPair (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) (R : HermQuot U e n) : ℂ :=
  ψ.quotChar e (hermQuotTrace U (B.map (QuotOE.mk U e)) R.1)

/-- Negated additive pairing character `(A, R) ↦ ψ_e(-Tr(A R))` on `HermQuot U e n`. -/
noncomputable def UnramifiedAddChar.hermQuotPairNeg (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (QuotOE U e)) (R : HermQuot U e n) : ℂ :=
  ψ.quotChar e (-hermQuotTrace U A R.1)

@[simp] theorem UnramifiedAddChar.norm_hermQuotPair (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ}
  (B : Matrix (Fin n) (Fin n) O_E)
    (R : HermQuot U e n) : ‖ψ.hermQuotPair e B R‖ = 1 := ψ.norm_quotChar e _

@[simp] theorem UnramifiedAddChar.norm_hermQuotPairNeg (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ}
  (A : Matrix (Fin n) (Fin n) (QuotOE U e))
    (R : HermQuot U e n) : ‖ψ.hermQuotPairNeg e A R‖ = 1 := ψ.norm_quotChar e _

/-- Full character orthogonality on `HermQuot U e n` (via Jacobowitz diagonalization). -/
theorem sum_hermQuotPair_eq_ite (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (QuotOE U e)} (hA : A.IsHermitian) [Decidable (A = 0)] :
    ∑ᶠ R : HermQuot U e n, ψ.quotChar e (hermQuotTrace U A R.1) =
      if A = 0 then (U.resCard : ℂ) ^ (n ^ 2 * e) else 0 := by
  let _ := Fintype.ofFinite (HermQuot U e n); rw [finsum_eq_sum_of_fintype]
  split_ifs with hA0
  · subst hA0
    have h1 : ∀ R : HermQuot U e n, ψ.quotChar e (hermQuotTrace U 0 R.1) = 1 := fun R ↦ by
      rw [hermQuotTrace_zero_left U ((mem_hermQuotAddSubgroup U e n R.1).mp R.2),
        AddChar.map_zero_eq_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, card_hermQuot, Nat.cast_pow]
  · let χ : AddChar (HermQuot U e n) ℂ :=
      ⟨fun R ↦ ψ.quotChar e (hermQuotTrace U A R.1),
       by change ψ.quotChar e (hermQuotTrace U A 0) = 1
          rw [hermQuotTrace_zero_right U hA, AddChar.map_zero_eq_one],
       fun R₁ R₂ ↦ by
         change ψ.quotChar e (hermQuotTrace U A (R₁.1 + R₂.1)) = _
         rw [hermQuotTrace_add_right U hA ((mem_hermQuotAddSubgroup U e n R₁.1).mp R₁.2)
           ((mem_hermQuotAddSubgroup U e n R₂.1).mp R₂.2), AddChar.map_add_eq_mul]⟩
    obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_quot U ⟨A, (mem_hermQuotAddSubgroup U e n A).mpr hA⟩
    let gq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g
    have hex : ∃ i : Fin n, ¬ U.ϖ ^ e ∣ d i := by
      by_contra hall; push Not at hall
      have hD0 : (Matrix.diagonal fun i ↦ algebraMap O O_E (d i)).map (QuotOE.mk U e) = 0 := by
        ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (map_dvd (algebraMap O O_E) (hall i)))
        · exact map_zero _
      exact hA0 (by rw [← gl_conj_cancel_left gq A, hdiag, hD0]; simp)
    rcases hex with ⟨i, hi⟩; obtain ⟨qb, hqb⟩ := ψ.exists_quotChar_mul_ne_one e hi
    let S₀ : Matrix (Fin n) (Fin n) (QuotOE U e) := Matrix.single i i (QuotOE.ofQuotO U e qb)
    have hS₀ : S₀.IsHermitian := Matrix.IsHermitian.ext fun p q ↦ by
      simp only [S₀, Matrix.single_apply, and_comm (a := i = q)]
      split_ifs
      · exact (QuotOE.star_eq_self_iff U e _).mpr ⟨qb, rfl⟩
      · exact star_zero _
    have hR₀ : (gq.val * S₀ * gq.valᴴ).IsHermitian := by
      simpa [Matrix.conjTranspose_conjTranspose] using isHermitian_conj_mat gq.valᴴ hS₀
    have htr : hermQuotTrace U A (gq.val * S₀ * gq.valᴴ) = QuotO.mk U e (d i) * qb := by
      rw [← hermQuotTrace_conj_gl U gq hA hS₀, hdiag]; apply QuotOE.ofQuotO_injective U e
      rw [ofQuotO_hermQuotTrace U (hdiag ▸ isHermitian_conj_mat gq.val hA) hS₀, map_mul,
        QuotOE.ofQuotO_mk]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
        Matrix.diagonal_apply, S₀, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun _ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm])
        (fun hp ↦ absurd (Finset.mem_univ i) hp),
        Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm])
        (fun hp ↦ absurd (Finset.mem_univ i) hp)]; simp
    exact addChar_sum_eq_zero_of_ne_one χ
      (g₀ := ⟨gq.val * S₀ * gq.valᴴ, (mem_hermQuotAddSubgroup U e n _).mpr hR₀⟩)
      (by change ψ.quotChar e (hermQuotTrace U A (gq.val * S₀ * gq.valᴴ)) ≠ 1; rwa [htr])

/-- Normalized finite-level character sum over the integral Hermitian lattice detecting the dual
lattice $\mathrm{Herm}_n^*(\mathcal{O}_E) = \mathrm{Herm}_n(\mathcal{O}_E)$. -/
noncomputable def dualLatticeIndicator (ψ : UnramifiedAddChar U) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) : ℂ :=
  let h := exists_pow_smul_integral U B
  ((U.resCard : ℂ) ^ (n ^ 2 * h.choose))⁻¹ *
    ∑ᶠ H : HermQuot U h.choose n,
      ψ.hermQuotPairNeg h.choose (h.choose_spec.choose.map (QuotOE.mk U h.choose)) H

/-- Exact support evaluation: `dualLatticeIndicator ψ B` equals `1` if `B` is dual-integral and
`0` otherwise. -/
theorem dualLatticeIndicator_eq_ite (ψ : UnramifiedAddChar U) {n : ℕ} {B : Matrix (Fin n) (Fin n) E}
    (hB : B.IsHermitian) [Decidable (IsDualIntegralHerm O O_E B)] :
    dualLatticeIndicator ψ B = if IsDualIntegralHerm O O_E B then 1 else 0 := by
  classical
  dsimp only [dualLatticeIndicator]
  set h := exists_pow_smul_integral U B; set e := h.choose; set B₀ := h.choose_spec.choose
  have hB₀_spec : B₀.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e) • B :=
    h.choose_spec.choose_spec
  have hBmh := isHermitian_map_quotOE U e (isHermitian_of_pow_smul_eq U hB hB₀_spec)
  have hsum : ∑ᶠ H : HermQuot U e n, ψ.hermQuotPairNeg e (B₀.map (QuotOE.mk U e)) H =
      if (-B₀.map (QuotOE.mk U e)) = 0 then (U.resCard : ℂ) ^ (n ^ 2 * e) else 0 := by
    have hcongr : ∀ H : HermQuot U e n,
        ψ.hermQuotPairNeg e (B₀.map (QuotOE.mk U e)) H =
          ψ.quotChar e (hermQuotTrace U (-B₀.map (QuotOE.mk U e)) H.1) := fun H ↦ by
      dsimp only [UnramifiedAddChar.hermQuotPairNeg]
      rw [hermQuotTrace_neg_left U hBmh ((mem_hermQuotAddSubgroup U e n H.1).mp H.2)]
    simp_rw [hcongr]; exact sum_hermQuotPair_eq_ite ψ e hBmh.neg
  have hiff : B₀.map (QuotOE.mk U e) = 0 ↔ IsIntegralHerm O_E B := by
    refine ⟨fun h0 ↦ (isIntegralHerm_iff O_E B).mpr ⟨hB, fun i j ↦ ?_⟩, fun hint ↦ ?_⟩
    · rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (congrFun (congrFun h0 i) j)) with ⟨c, hc⟩
      refine ⟨c, mul_pow_varpi_cancel_E U e ?_⟩
      have hspec := congrFun (congrFun hB₀_spec i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hspec
      rw [← hspec, hc, map_mul, ← IsScalarTower.algebraMap_apply O O_E E]
    · rcases exists_integral_lift_of_isIntegralHerm U hint with ⟨C, _, hC⟩; ext i j
      have hB₀_eq : B₀ i j = algebraMap O O_E (U.ϖ ^ e) * C i j := U.algebraMap_OE_E_inj (by
        have hspec := congrFun (congrFun hB₀_spec i) j; have hCi := congrFun (congrFun hC i) j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hspec hCi
        rw [hspec, ← hCi, map_mul, ← IsScalarTower.algebraMap_apply O O_E E])
      have hz : QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ e)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp only [Matrix.map_apply, Matrix.zero_apply, hB₀_eq, map_mul, hz, zero_mul]
  rw [hsum]
  by_cases hdual : IsDualIntegralHerm O O_E B
  · have hint : IsIntegralHerm O_E B := (isDualIntegralHerm_iff_isIntegralHerm U B).mp hdual
    simp only [hdual, neg_eq_zero.mpr (hiff.mpr hint), ↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr U.resCard_pos.ne'))
  · have hnot : ¬ IsIntegralHerm O_E B := fun hi ↦
      hdual ((isDualIntegralHerm_iff_isIntegralHerm U B).mpr hi)
    simp only [hdual, show -B₀.map (QuotOE.mk U e) ≠ 0 from fun h0 ↦
      hnot (hiff.mp (neg_eq_zero.mp h0)), ↓reduceIte, mul_zero]

theorem dualLatticeIndicator_eq_ite_isIntegralHerm (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) E} (hB : B.IsHermitian) [Decidable (IsIntegralHerm O_E B)] :
    dualLatticeIndicator ψ B = if IsIntegralHerm O_E B then 1 else 0 := by
  classical
  rw [dualLatticeIndicator_eq_ite ψ hB]
  by_cases h : IsIntegralHerm O_E B
  · simp [h, (isDualIntegralHerm_iff_isIntegralHerm U B).mpr h]
  · simp [h, (isDualIntegralHerm_iff_isIntegralHerm U B).not.mpr h]

/-! ### Section 3: Local Hermitian Siegel Series, Support, Invariance, and Convergence -/

private theorem mul_pow_varpi_cancel_OE' (U : UnramifiedQuadEtale O F O_E E) :
    ∀ (k : ℕ) {x y : O_E}, algebraMap O O_E (U.ϖ ^ k) * x = algebraMap O O_E (U.ϖ ^ k) * y → x = y
  | 0, _, _, h => by simpa using h
  | k + 1, _, _, h => mul_pow_varpi_cancel_OE' U k
      (U.mul_varpi_cancel_OE (by simpa [pow_succ', map_mul, mul_assoc] using h))

private def quotOEEmbedLe (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (y : QuotOE U e₁) : QuotOE U e₂ :=
  Quotient.liftOn' y (fun a ↦ QuotOE.mk U e₂ (algebraMap O O_E (U.ϖ ^ (e₂ - e₁)) * a))
    fun a b hab ↦ by
      rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by
        rw [← mul_sub, hc, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel h]⟩)

private theorem quotOEEmbedLe_injective (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ}
    (h : e₁ ≤ e₂) : Function.Injective (quotOEEmbedLe U h) := fun x y hxy ↦
  Quotient.inductionOn₂' x y (fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab) with ⟨c, hc⟩
    rw [← mul_sub, show U.ϖ ^ e₂ = U.ϖ ^ (e₂ - e₁) * U.ϖ ^ e₁ by
      rw [← pow_add, Nat.sub_add_cancel h], map_mul, mul_assoc] at hc
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨c, mul_pow_varpi_cancel_OE' U (e₂ - e₁) hc⟩)) hxy

private def hermQuotEmbedLe (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) {n : ℕ}
    (R : HermQuot U e₁ n) : HermQuot U e₂ n :=
  ⟨R.1.map (quotOEEmbedLe U h), (mem_hermQuotAddSubgroup U e₂ n _).mpr
    (Matrix.IsHermitian.ext fun i j ↦ by
      have hstar : ∀ x : QuotOE U e₁, star (quotOEEmbedLe U h x) = quotOEEmbedLe U h (star x) := by
        intro x; obtain ⟨a, rfl⟩ := quotOE_mk_surj U e₁ x
        change star (QuotOE.mk U e₂ _) = QuotOE.mk U e₂ _
        rw [QuotOE.mk_star, star_mul, U.star_algebraMap_O_OE, mul_comm]
      simp only [Matrix.map_apply, hstar, ((mem_hermQuotAddSubgroup U e₁ n R.1).mp R.2).apply])⟩

private theorem denomExpQuot_pow_smul (U : UnramifiedQuadEtale O F O_E E) {n : ℕ} :
    ∀ (d e₀ : ℕ) (A : Matrix (Fin n) (Fin n) O_E),
      denomExpQuot U ((algebraMap O O_E (U.ϖ ^ d) • A).map (QuotOE.mk U (e₀ + d))) =
        denomExpQuot U (A.map (QuotOE.mk U e₀))
  | 0, _, _ => by simp
  | d + 1, e₀, A => by
    have h1 : algebraMap O O_E (U.ϖ ^ (d + 1)) • A =
        algebraMap O O_E U.ϖ • (algebraMap O O_E (U.ϖ ^ d) • A) :=
      Matrix.ext fun _ _ ↦ by simp [pow_succ', map_mul, mul_assoc]
    rw [h1, ← Nat.add_assoc, denomExpQuot_embed, denomExpQuot_pow_smul U d e₀ A]

private theorem denomExpQuot_hermQuotEmbedLe (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ}
    (h : e₁ ≤ e₂) {n : ℕ} (R : HermQuot U e₁ n) :
    denomExpQuot U (hermQuotEmbedLe U h R).1 = denomExpQuot U R.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; obtain ⟨A, _, hA⟩ := exists_herm_lift_quot U R
  have h1 : (hermQuotEmbedLe U h R).1 =
      (algebraMap O O_E (U.ϖ ^ d) • A).map (QuotOE.mk U (e₁ + d)) := by
    ext i j; change quotOEEmbedLe U h (R.1 i j) = _
    rw [← hA, Matrix.map_apply]; change QuotOE.mk U (e₁ + d) _ = _
    rw [Nat.add_sub_cancel_left]; rfl
  rw [h1, ← hA]; exact denomExpQuot_pow_smul U d e₁ A

private theorem hermQuotPair_hermQuotEmbedLe (ψ : UnramifiedAddChar U) {e₁ e₂ : ℕ} (h : e₁ ≤
    e₂) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (R : HermQuot U e₁ n) :
    ψ.hermQuotPair e₂ B (hermQuotEmbedLe U h R) = ψ.hermQuotPair e₁ B R := by
  obtain ⟨A, hAh, hA⟩ := exists_herm_lift_quot U R
  rcases (U.star_eq_self_int_iff _).mp (star_trace_mul_of_isHermitian hB hAh) with ⟨t, ht⟩
  have htr1 : hermQuotTrace U (B.map (QuotOE.mk U e₁)) R.1 = QuotO.mk U e₁ t :=
    QuotOE.ofQuotO_injective U e₁ (by
      rw [ofQuotO_hermQuotTrace U (isHermitian_map_quotOE U e₁ hB)
        ((mem_hermQuotAddSubgroup U e₁ n R.1).mp R.2), ← hA, ← Matrix.map_mul, QuotOE.ofQuotO_mk,
        ht]; simp [Matrix.trace, Matrix.diag])
  have hR2 : (hermQuotEmbedLe U h R).1 =
      (algebraMap O O_E (U.ϖ ^ (e₂ - e₁)) • A).map (QuotOE.mk U e₂) := by
    ext i j; change quotOEEmbedLe U h (R.1 i j) = _; rw [← hA, Matrix.map_apply]; rfl
  have htr2 : hermQuotTrace U (B.map (QuotOE.mk U e₂)) (hermQuotEmbedLe U h R).1 =
      QuotO.mk U e₂ (U.ϖ ^ (e₂ - e₁) * t) :=
    QuotOE.ofQuotO_injective U e₂ (by
      rw [ofQuotO_hermQuotTrace U (isHermitian_map_quotOE U e₂ hB)
          ((mem_hermQuotAddSubgroup U e₂ n _).mp (hermQuotEmbedLe U h R).2),
        hR2, ← Matrix.map_mul, Matrix.mul_smul, QuotOE.ofQuotO_mk, map_mul, ht]
      simp [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum])
  dsimp only [UnramifiedAddChar.hermQuotPair]
  rw [htr1, htr2, UnramifiedAddChar.quotChar_mk, UnramifiedAddChar.quotChar_mk,
    show U.ϖ ^ e₂ = U.ϖ ^ (e₂ - e₁) * U.ϖ ^ e₁ by rw [← pow_add, Nat.sub_add_cancel h],
    map_mul, map_mul, mul_div_mul_left _ _ (alg_pow_varpi_ne_zero U (e₂ - e₁))]

/-- Upper bound `denomExpQuot U R.1 ≤ n * e` for every `R : HermQuot U e n`. -/
theorem denomExpQuot_le_mul (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : HermQuot U e n) : denomExpQuot U R.1 ≤ n * e := by
  classical
  obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_quot U R
  rw [← denomExpQuot_conj_gl U (Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g) R.1, hdiag,
    denomExpQuot_diagonal]
  calc ∑ i : Fin n, (if d i = 0 then 0 else e - min (valO U (d i)) e)
      ≤ ∑ _i : Fin n, e := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = n * e := by simp

private theorem pow_dvd_of_sum_denom_le [DecidableEq O] (U : UnramifiedQuadEtale O F O_E E)
    {n e₁ e₂ : ℕ} (d : Fin n → O)
    (hsum : ∑ i : Fin n, (if d i = 0 then 0 else e₂ - min (valO U (d i)) e₂) ≤ e₁) (i : Fin n) :
    U.ϖ ^ (e₂ - e₁) ∣ d i := by
  have hle := le_trans (Finset.single_le_sum
    (f := fun j ↦ if d j = 0 then 0 else e₂ - min (valO U (d j)) e₂)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hsum
  by_cases hdi : d i = 0
  · simp [hdi]
  · simp only [hdi, ↓reduceIte] at hle
    exact (pow_varpi_dvd_iff_le_valO U hdi (e₂ - e₁)).mpr (by omega)

private theorem smul_diagonal_of_mul_eq (U : UnramifiedQuadEtale O F O_E E) {n k : ℕ}
    {c d : Fin n → O} (hc : ∀ i, d i = U.ϖ ^ k * c i) :
    algebraMap O O_E (U.ϖ ^ k) • Matrix.diagonal (fun i ↦ algebraMap O O_E (c i)) =
      Matrix.diagonal (fun i ↦ algebraMap O O_E (d i)) := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [← map_mul, ← hc i]
  · simp

private theorem exists_hermQuotEmbedLe_of_denomExpQuot_le (U : UnramifiedQuadEtale O F O_E E)
    {e₁ e₂ n : ℕ} (h : e₁ ≤ e₂) (R : HermQuot U e₂ n) (hd : denomExpQuot U R.1 ≤ e₁) :
    ∃ R₀ : HermQuot U e₁ n, hermQuotEmbedLe U h R₀ = R := by
  classical
  obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_quot U R
  let gq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e₂) g
  have hsum : ∑ i : Fin n, (if d i = 0 then 0 else e₂ - min (valO U (d i)) e₂) ≤ e₁ := by
    rwa [← denomExpQuot_diagonal U e₂ d, ← hdiag, denomExpQuot_conj_gl]
  choose c hc using pow_dvd_of_sum_denom_le U (e₁ := e₁) d hsum
  let D₀ : Matrix (Fin n) (Fin n) O_E := Matrix.diagonal fun i ↦ algebraMap O O_E (c i)
  have hD₀ : D₀.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simp only [D₀, Matrix.diagonal_apply]; by_cases hij : j = i
    · subst hij; simp [U.star_algebraMap_O_OE]
    · simp [hij, Ne.symm hij]
  let A₀ : Matrix (Fin n) (Fin n) O_E := g.invᴴ * D₀ * g.inv
  refine ⟨⟨A₀.map (QuotOE.mk U e₁), (mem_hermQuotAddSubgroup U e₁ n _).mpr
    (isHermitian_map_quotOE U e₁ (isHermitian_conj_mat g.inv hD₀))⟩, Subtype.ext ?_⟩
  have hA_eq : (algebraMap O O_E (U.ϖ ^ (e₂ - e₁)) • A₀).map (QuotOE.mk U e₂) = R.1 := by
    rw [show algebraMap O O_E (U.ϖ ^ (e₂ - e₁)) • A₀ =
        g.invᴴ * (algebraMap O O_E (U.ϖ ^ (e₂ - e₁)) • D₀) * g.inv by simp [A₀],
      smul_diagonal_of_mul_eq U hc, Matrix.map_mul, Matrix.map_mul, ← hdiag,
      show (g.invᴴ).map (QuotOE.mk U e₂) = gq.invᴴ by
        ext i j; simp only [Matrix.map_apply, Matrix.conjTranspose_apply]; rfl,
      show g.inv.map (QuotOE.mk U e₂) = gq.inv from rfl, gl_conj_cancel_left]
  rw [← hA_eq]; ext i j; rfl

/-- If a Hermitian matrix `R` over `E` has `denomExp U R ≤ m`, then `ϖ^m • R` is integral. -/
theorem denomExp_le_implies_pow_smul_integral (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {R : Matrix (Fin n) (Fin n) E} (hR : R.IsHermitian) {m : ℕ} (hm : denomExp U R ≤ m) :
    ∃ A : Matrix (Fin n) (Fin n) O_E,
      A.IsHermitian ∧ A.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ m) • R := by
  classical
  obtain ⟨e, A₁, hA₁⟩ := exists_pow_smul_integral U R
  let e₂ : ℕ := max e m; let A₂ := algebraMap O O_E (U.ϖ ^ (e₂ - e)) • A₁
  have hA₂ : A₂.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e₂) • R := by
    ext i j; have hij := congrFun (congrFun hA₁ i) j
    simp only [A₂, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [map_mul, hij, ← mul_assoc, ← IsScalarTower.algebraMap_apply O O_E E, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (le_max_left e m)]
  obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_integral U (isHermitian_of_pow_smul_eq U hR hA₂)
  have hsum : ∑ i : Fin n, (if d i = 0 then 0 else e₂ - min (valO U (d i)) e₂) ≤ m := by
    rw [← denomExpQuot_diagonal U e₂ d, ← hdiag, Matrix.map_mul, Matrix.map_mul]
    exact (denomExpQuot_conj_gl U (Matrix.GeneralLinearGroup.map (QuotOE.mk U e₂) g)
      (A₂.map (QuotOE.mk U e₂))).trans_le ((denomExp_eq_denomExpQuot U hA₂).symm ▸ hm)
  choose c hc using pow_dvd_of_sum_denom_le U (e₁ := m) d hsum
  let A : Matrix (Fin n) (Fin n) O_E :=
    g.invᴴ * Matrix.diagonal (fun i ↦ algebraMap O O_E (c i)) * g.inv
  have hmul : algebraMap O O_E (U.ϖ ^ (e₂ - m)) • A = A₂ := by
    rw [show algebraMap O O_E (U.ϖ ^ (e₂ - m)) • A = g.invᴴ * (algebraMap O O_E (U.ϖ ^ (e₂ - m)) •
      Matrix.diagonal (fun i ↦ algebraMap O O_E (c i))) * g.inv by simp [A],
      smul_diagonal_of_mul_eq U hc, ← hdiag, gl_conj_cancel_left]
  have hAmap : A.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ m) • R := by
    ext i j; refine mul_pow_varpi_cancel_E U (e₂ - m) ?_
    have hmij := congrFun (congrFun hmul i) j; have h2ij := congrFun (congrFun hA₂ i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hmij h2ij ⊢
    rw [IsScalarTower.algebraMap_apply O O_E E, ← map_mul, hmij, h2ij, ← mul_assoc,
      ← IsScalarTower.algebraMap_apply O O_E E, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (le_max_right e m)]
  exact ⟨A, isHermitian_of_pow_smul_eq U hR hAmap, hAmap⟩

/-- Truncated level-`e` Hermitian Siegel series for an integral matrix `B`. -/
noncomputable def truncSiegelSeries (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) (T : ℂ) : ℂ :=
  ∑ᶠ R : HermQuot U e n, ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1

/-- The `T^m` coefficient of the local Hermitian Siegel series for an integral matrix `B`. -/
noncomputable def siegelCoeffInt (ψ : UnramifiedAddChar U) {n : ℕ} (B : Matrix (Fin n) (Fin n) O_E)
    (m : ℕ) : ℂ :=
  ∑ᶠ R : HermQuot U m n, if denomExpQuot U R.1 = m then ψ.hermQuotPair m B R else 0

/-- The full local Hermitian Siegel series $b_v(B; T)$ for an arbitrary Hermitian matrix `B` over
`E`, supported on the dual lattice $\mathrm{Herm}_n^*(\mathcal{O}_E)$. -/
noncomputable def localSiegelSeries (ψ : UnramifiedAddChar U) {n : ℕ} (B : Matrix (Fin n) (Fin n) E)
    (T : ℂ) : ℂ := by
  classical
  exact dualLatticeIndicator ψ B *
    ∑' m : ℕ, (if h : IsIntegralHerm O_E B then
      siegelCoeffInt ψ (exists_integral_lift_of_isIntegralHerm U h).choose m else 0) * T ^ m

/-- Exact level-`e` stabilization: for any `m ≤ e`, the `denomExpQuot = m` slice of
`HermQuot U e n` reproduces `siegelCoeffInt ψ B m`. -/
theorem siegelCoeffInt_eq_level (ψ : UnramifiedAddChar U) {e m n : ℕ} (hme : m ≤ e)
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    (∑ᶠ R : HermQuot U e n, if denomExpQuot U R.1 = m then ψ.hermQuotPair e B R else 0) =
      siegelCoeffInt ψ B m := by
  classical
  let _ := Fintype.ofFinite (HermQuot U e n); let _ := Fintype.ofFinite (HermQuot U m n)
  dsimp only [siegelCoeffInt]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_filter, ← Finset.sum_filter]
  symm; exact Finset.sum_nbij (hermQuotEmbedLe U hme)
    (fun R hR ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [denomExpQuot_hermQuotEmbedLe]; exact (Finset.mem_filter.mp hR).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Matrix.ext fun i j ↦
      quotOEEmbedLe_injective U hme (congrFun (congrFun (congrArg Subtype.val h) i) j)))
    (fun R hR ↦ by
      have hd : denomExpQuot U R.1 = m := (Finset.mem_filter.mp hR).2
      obtain ⟨R₀, rfl⟩ := exists_hermQuotEmbedLe_of_denomExpQuot_le U hme R hd.le
      exact ⟨R₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [denomExpQuot_hermQuotEmbedLe] at hd⟩, rfl⟩)
    (fun R _ ↦ (hermQuotPair_hermQuotEmbedLe ψ hme hB R).symm)

private theorem sum_hermQuot_conj_gl (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ} (g : GL (Fin n) O_E)
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (φ : ℂ → ℕ → ℂ) :
    ∑ᶠ R : HermQuot U e n, φ (ψ.hermQuotPair e (g.valᴴ * B * g.val) R) (denomExpQuot U R.1) =
      ∑ᶠ R : HermQuot U e n, φ (ψ.hermQuotPair e B R) (denomExpQuot U R.1) := by
  let _ := Fintype.ofFinite (HermQuot U e n)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let gq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g
  let gqH : GL (Fin n) (QuotOE U e) := ⟨gq.valᴴ, gq.invᴴ,
    by rw [← Matrix.conjTranspose_mul, gq.inv_val, Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul, gq.val_inv, Matrix.conjTranspose_one]⟩
  let eConj : HermQuot U e n ≃ HermQuot U e n :=
    ⟨fun R ↦ ⟨gq.val * R.1 * gq.valᴴ, (mem_hermQuotAddSubgroup U e n _).mpr (by
        simpa [Matrix.conjTranspose_conjTranspose] using
          isHermitian_conj_mat gq.valᴴ ((mem_hermQuotAddSubgroup U e n R.1).mp R.2))⟩,
     fun R ↦ ⟨gq.inv * R.1 * gq.invᴴ, (mem_hermQuotAddSubgroup U e n _).mpr (by
        simpa [Matrix.conjTranspose_conjTranspose] using
          isHermitian_conj_mat gq.invᴴ ((mem_hermQuotAddSubgroup U e n R.1).mp R.2))⟩,
     fun R ↦ Subtype.ext (by
        simpa [gqH, Matrix.conjTranspose_conjTranspose] using gl_conj_cancel_left gqH R.1),
     fun R ↦ Subtype.ext (by
        simpa [gqH, Matrix.conjTranspose_conjTranspose] using gl_conj_cancel_left gqH⁻¹ R.1)⟩
  have hmap : (g.valᴴ * B * g.val).map (QuotOE.mk U e) =
      gq.valᴴ * B.map (QuotOE.mk U e) * gq.val := by rw [Matrix.map_mul, Matrix.map_mul]; rfl
  refine Fintype.sum_equiv eConj _ _ fun R ↦ ?_
  have hd : denomExpQuot U (eConj R).1 = denomExpQuot U R.1 := denomExpQuot_mul_gl U gq gqH R.1
  dsimp only [UnramifiedAddChar.hermQuotPair]
  rw [hmap, hermQuotTrace_conj_gl U gq (isHermitian_map_quotOE U e hB)
    ((mem_hermQuotAddSubgroup U e n R.1).mp R.2), hd]; rfl

theorem truncSiegelSeries_conj_gl (ψ : UnramifiedAddChar U) (e : ℕ) {n : ℕ} (g : GL (Fin n) O_E)
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (T : ℂ) :
    truncSiegelSeries ψ e (g.valᴴ * B * g.val) T = truncSiegelSeries ψ e B T :=
  sum_hermQuot_conj_gl ψ e g hB fun z d ↦ z * T ^ d

theorem siegelCoeffInt_conj_gl (ψ : UnramifiedAddChar U) {n : ℕ} (g : GL (Fin n) O_E)
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (m : ℕ) :
    siegelCoeffInt ψ (g.valᴴ * B * g.val) m = siegelCoeffInt ψ B m :=
  sum_hermQuot_conj_gl ψ m g hB fun z d ↦ if d = m then z else 0

/-- Exact dual-lattice support criterion: `localSiegelSeries ψ B T = 0` whenever `B` is not
dual-integral. -/
theorem localSiegelSeries_eq_zero_of_not_dualIntegral (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) E} (hB : B.IsHermitian)
    (hnot : ¬ IsDualIntegralHerm O O_E B) (T : ℂ) : localSiegelSeries ψ B T = 0 := by
  classical
  dsimp only [localSiegelSeries]
  rw [dualLatticeIndicator_eq_ite ψ hB, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]

/-- Evaluation of `localSiegelSeries` on an integral Hermitian matrix `B₀`. -/
theorem localSiegelSeries_of_integral (ψ : UnramifiedAddChar U) {n : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) O_E} (hB₀ : B₀.IsHermitian)
    (T : ℂ) :
    localSiegelSeries ψ (B₀.map (algebraMap O_E E)) T =
      ∑' m : ℕ, siegelCoeffInt ψ B₀ m * T ^ m := by
  classical
  have hBh : (B₀.map (algebraMap O_E E)).IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simp only [Matrix.map_apply, ← U.star_algebraMap_OE_E, hB₀.apply]
  have hint : IsIntegralHerm O_E (B₀.map (algebraMap O_E E)) :=
    (isIntegralHerm_iff O_E _).mpr ⟨hBh, fun i j ↦ ⟨B₀ i j, rfl⟩⟩
  have hlift : (exists_integral_lift_of_isIntegralHerm U hint).choose = B₀ :=
    Matrix.ext fun i j ↦ U.algebraMap_OE_E_inj
      (congrFun (congrFun (exists_integral_lift_of_isIntegralHerm U hint).choose_spec.2 i) j)
  dsimp only [localSiegelSeries]
  rw [dualLatticeIndicator_eq_ite_isIntegralHerm ψ hBh,
    ite_eq_left_iff.mpr (fun h ↦ absurd hint h), one_mul]
  congr 1; funext m; simp only [hint, ↓reduceDIte, hlift]

/-- $\mathrm{GL}_n(\mathcal{O}_E)$-invariance of `localSiegelSeries`. -/
theorem localSiegelSeries_conj_gl (ψ : UnramifiedAddChar U) {n : ℕ} (g : GL (Fin n) O_E)
    {B : Matrix (Fin n) (Fin n) E} (hB : B.IsHermitian) (T : ℂ) :
    localSiegelSeries ψ
        ((g.val.map (algebraMap O_E E))ᴴ * B * g.val.map (algebraMap O_E E)) T =
      localSiegelSeries ψ B T := by
  let gE : GL (Fin n) E := Matrix.GeneralLinearGroup.map (algebraMap O_E E) g
  have hgE_val : gE.val = g.val.map (algebraMap O_E E) := rfl
  have hgE_inv : gE.inv = g.inv.map (algebraMap O_E E) := rfl
  rw [← hgE_val]; have hBg := isHermitian_conj_mat gE.val hB
  by_cases hint : IsIntegralHerm O_E B
  · obtain ⟨B₀, hB₀h, rfl⟩ := exists_integral_lift_of_isIntegralHerm U hint
    have hmapH : (g.valᴴ).map (algebraMap O_E E) = gE.valᴴ := Matrix.ext fun i j ↦ by
      change algebraMap O_E E (star (g.val j i)) = star (algebraMap O_E E (g.val j i))
      exact U.star_algebraMap_OE_E _
    rw [show gE.valᴴ * B₀.map (algebraMap O_E E) * gE.val =
          (g.valᴴ * B₀ * g.val).map (algebraMap O_E E) by
        rw [Matrix.map_mul, Matrix.map_mul, hmapH, hgE_val],
      localSiegelSeries_of_integral ψ (isHermitian_conj_mat g.val hB₀h),
      localSiegelSeries_of_integral ψ hB₀h]
    congr 1; funext m; rw [siegelCoeffInt_conj_gl ψ g hB₀h m]
  · have hnotg : ¬ IsIntegralHerm O_E (gE.valᴴ * B * gE.val) := fun hgint ↦ hint (by
      obtain ⟨C, _, hC⟩ := exists_integral_lift_of_isIntegralHerm U hgint
      have hmapI : (g.invᴴ).map (algebraMap O_E E) = gE.invᴴ := Matrix.ext fun i j ↦ by
        change algebraMap O_E E (star (g.inv j i)) = star (algebraMap O_E E (g.inv j i))
        exact U.star_algebraMap_OE_E _
      have hBeq : B = (g.invᴴ * C * g.inv).map (algebraMap O_E E) := by
        rw [Matrix.map_mul, Matrix.map_mul, hmapI, ← hgE_inv, hC]
        exact (gl_conj_cancel_left gE B).symm
      exact (isIntegralHerm_iff O_E B).mpr
        ⟨hB, fun i j ↦ ⟨(g.invᴴ * C * g.inv) i j, by rw [hBeq]; rfl⟩⟩)
    rw [localSiegelSeries_eq_zero_of_not_dualIntegral ψ hBg
        (by rwa [isDualIntegralHerm_iff_isIntegralHerm U]),
      localSiegelSeries_eq_zero_of_not_dualIntegral ψ hB
        (by rwa [isDualIntegralHerm_iff_isIntegralHerm U])]

/-- Elementary growth bound `‖siegelCoeffInt ψ B m‖ ≤ q^(n^2 * m)`. -/
theorem norm_siegelCoeffInt_le (ψ : UnramifiedAddChar U) {n : ℕ} (B : Matrix (Fin n) (Fin n) O_E)
    (m : ℕ) :
    ‖siegelCoeffInt ψ B m‖ ≤ ((U.resCard : ℝ) ^ (n ^ 2)) ^ m := by
  let _ := Fintype.ofFinite (HermQuot U m n)
  dsimp only [siegelCoeffInt]; rw [finsum_eq_sum_of_fintype]
  calc ‖∑ R : HermQuot U m n, if denomExpQuot U R.1 = m then ψ.hermQuotPair m B R else 0‖
      ≤ ∑ R : HermQuot U m n,
          ‖if denomExpQuot U R.1 = m then ψ.hermQuotPair m B R else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _R : HermQuot U m n, (1 : ℝ) := Finset.sum_le_sum fun R _ ↦ by
        split_ifs
        · rw [UnramifiedAddChar.norm_hermQuotPair]
        · simp
    _ = ((U.resCard : ℝ) ^ (n ^ 2)) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Nat.card_eq_fintype_card, card_hermQuot, Nat.cast_pow, pow_mul]

/-- Absolute convergence of the local Hermitian Siegel series for `‖T‖ * q^(n^2) < 1`. -/
theorem summable_siegelCoeffInt (ψ : UnramifiedAddChar U) {n : ℕ} (B : Matrix (Fin n) (Fin n) O_E)
    {T : ℂ}
    (hT : ‖T‖ * (U.resCard : ℝ) ^ (n ^ 2) < 1) :
    Summable (fun m : ℕ ↦ siegelCoeffInt ψ B m * T ^ m) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)) (by rwa [mul_comm])) fun m ↦ ?_
  rw [norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_siegelCoeffInt_le ψ B m) (pow_nonneg (norm_nonneg _) m)

/-- Convergence of the truncated level-`e` Siegel series to the full power series as `e → ∞`. -/
theorem tendsto_truncSiegelSeries (ψ : UnramifiedAddChar U) {n : ℕ} {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian)
    {T : ℂ} (hT : ‖T‖ * (U.resCard : ℝ) ^ (n ^ 2) < 1) :
    Filter.Tendsto (fun e ↦ truncSiegelSeries ψ e B T) Filter.atTop
      (nhds (∑' m : ℕ, siegelCoeffInt ψ B m * T ^ m)) := by
  have hpartial :=
    ((summable_siegelCoeffInt ψ B hT).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff_bound : ∀ e : ℕ,
      ‖truncSiegelSeries ψ e B T -
          ∑ m ∈ Finset.range (e + 1), siegelCoeffInt ψ B m * T ^ m‖ ≤
        ((U.resCard : ℝ) ^ (n ^ 2) * ‖T‖) ^ e := fun e ↦ by
    let _ := Fintype.ofFinite (HermQuot U e n)
    have hTle1 : ‖T‖ ≤ 1 := by
      have hq1 : (1 : ℝ) ≤ (U.resCard : ℝ) ^ (n ^ 2) :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ U.resCard by have := U.two_le_resCard; omega))
      nlinarith [norm_nonneg T]
    have hlow : ∑ m ∈ Finset.range (e + 1), siegelCoeffInt ψ B m * T ^ m =
        ∑ R ∈ Finset.univ.filter (fun R : HermQuot U e n ↦ denomExpQuot U R.1 ≤ e),
          ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1 := by
      have hstep : ∀ m ∈ Finset.range (e + 1),
          siegelCoeffInt ψ B m * T ^ m = ∑ R : HermQuot U e n,
            if denomExpQuot U R.1 = m then ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1 else 0 :=
        fun m hm ↦ by
          rw [← siegelCoeffInt_eq_level ψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hB,
            finsum_eq_sum_of_fintype, Finset.sum_mul]
          exact Finset.sum_congr rfl fun R _ ↦ by split_ifs with hd <;> simp [hd]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hle : denomExpQuot U R.1 ≤ e
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single (denomExpQuot U R.1) (fun _ _ hm ↦ by simp [Ne.symm hm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot)]; simp
      · simp only [hle, ↓reduceIte]
        exact Finset.sum_eq_zero fun m hm ↦ by
          have := Finset.mem_range.mp hm; simp [show denomExpQuot U R.1 ≠ m by omega]
    have htail : truncSiegelSeries ψ e B T -
        ∑ m ∈ Finset.range (e + 1), siegelCoeffInt ψ B m * T ^ m =
        ∑ R ∈ Finset.univ.filter (fun R : HermQuot U e n ↦ ¬ denomExpQuot U R.1 ≤ e),
          ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1 := by
      dsimp only [truncSiegelSeries]; rw [finsum_eq_sum_of_fintype, hlow]
      have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (HermQuot U e n))
        (fun R ↦ denomExpQuot U R.1 ≤ e) (fun R ↦ ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1)
      linear_combination -hsp
    rw [htail]
    calc ‖∑ R ∈ Finset.univ.filter (fun R : HermQuot U e n ↦ ¬ denomExpQuot U R.1 ≤ e),
            ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1‖
        ≤ ∑ R ∈ Finset.univ.filter (fun R : HermQuot U e n ↦ ¬ denomExpQuot U R.1 ≤ e),
            ‖ψ.hermQuotPair e B R * T ^ denomExpQuot U R.1‖ := norm_sum_le _ _
      _ ≤ ∑ _R ∈ Finset.univ.filter (fun R : HermQuot U e n ↦ ¬ denomExpQuot U R.1 ≤ e),
            ‖T‖ ^ e := Finset.sum_le_sum fun R hR ↦ by
          rw [norm_mul, UnramifiedAddChar.norm_hermQuotPair, one_mul, norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg T) hTle1
            (le_of_not_ge (Finset.mem_filter.mp hR).2)
      _ ≤ ∑ _R : HermQuot U e n, ‖T‖ ^ e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ pow_nonneg (norm_nonneg T) e
      _ = ((U.resCard : ℝ) ^ (n ^ 2) * ‖T‖) ^ e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
            card_hermQuot, Nat.cast_pow, pow_mul, mul_pow]
  have hzero := squeeze_zero_norm hdiff_bound (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)) (by rwa [mul_comm]))
  simpa using hpartial.add hzero

theorem tendsto_truncSiegelSeries_localSiegelSeries (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian)
    {T : ℂ} (hT : ‖T‖ * (U.resCard : ℝ) ^ (n ^ 2) < 1) :
    Filter.Tendsto (fun e ↦ truncSiegelSeries ψ e B T) Filter.atTop
      (nhds (localSiegelSeries ψ (B.map (algebraMap O_E E)) T)) := by
  rw [localSiegelSeries_of_integral ψ hB]; exact tendsto_truncSiegelSeries ψ hB hT

/-! ### Section 4: Exact 1-Variable and Matrix Norm Gauss Sums (Split and Inert) -/

private theorem valO_neg (U : UnramifiedQuadEtale O F O_E E) (a : O) : valO U (-a) = valO U a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [show -a = ((-1 : Oˣ) : O) * a by simp, valO_mul U (-1 : Oˣ).ne_zero ha,
      valO_unit U (-1 : Oˣ).isUnit, zero_add]

private theorem zpow_neg_two_mul (q : ℂ) (e : ℕ) : q ^ (-(2 * (e : ℤ))) = (q ^ (2 * e))⁻¹ := by
  rw [show -(2 * (e : ℤ)) = -((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

private theorem card_ker_projLe (U : UnramifiedQuadEtale O F O_E E) {m e : ℕ} (hme : m ≤ e) :
    Nat.card (QuotOE.projLe U hme).toAddMonoidHom.ker = U.resCard ^ (2 * (e - m)) := by
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (QuotOE.projLe U hme).toAddMonoidHom.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (QuotOE.projLe U hme).toAddMonoidHom (QuotOE.projLe_surjective U hme)).toEquiv,
    QuotOE.card, QuotOE.card, show U.resCard ^ (2 * e) =
      U.resCard ^ (2 * m) * U.resCard ^ (2 * (e - m)) by rw [← pow_add]; congr 1; omega] at hlag
  exact Nat.eq_of_mul_eq_mul_left (pow_pos U.resCard_pos _) hlag.symm

private theorem normGaussSum_split_one (ψ : UnramifiedAddChar U) (hsplit : U.quadSign = 1) (m : ℕ) :
    (U.resCard : ℂ) ^ (-(2 * (m : ℤ))) *
        ∑ᶠ z : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m z) =
      ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ m := by
  classical
  let _ := Fintype.ofFinite (QuotOE U m); let _ := Fintype.ofFinite (QuotO U m)
  rw [finsum_eq_sum_of_fintype, hsplit]; rcases U.split_compat hsplit with ⟨eO, _, _⟩
  let mkP (proj : SwapProd O →+* O) (hproj : ∀ a, proj (algebraMap O (SwapProd O) a) = a) :
      QuotOE U m →+* QuotO U m :=
    Ideal.Quotient.lift _ ((QuotO.mk U m).comp (proj.comp eO.toRingHom)) fun x hx ↦ by
      rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
      change QuotO.mk U m (proj (eO (algebraMap O O_E (U.ϖ ^ m) * c))) = 0
      rw [map_mul, AlgEquivClass.commutes, map_mul, hproj]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
  let p1 := mkP ⟨⟨⟨SwapProd.fst, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩ (fun _ ↦ rfl)
  let p2 := mkP ⟨⟨⟨SwapProd.snd, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩ (fun _ ↦ rfl)
  let eQ : QuotOE U m ≃ QuotO U m × QuotO U m := Equiv.ofBijective (fun z ↦ (p1 z, p2 z))
    ⟨fun x y h ↦ Quotient.inductionOn₂' x y (fun a b hab ↦ by
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.fst hab)) with
        ⟨c₁, h₁⟩
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.snd hab)) with
        ⟨c₂, h₂⟩
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        ⟨eO.symm ⟨c₁, c₂⟩, eO.toEquiv.injective ?_⟩)
      change eO (a - b) = eO (algebraMap O O_E (U.ϖ ^ m) * eO.symm ⟨c₁, c₂⟩)
      rw [map_sub, map_mul, AlgEquivClass.commutes, eO.apply_symm_apply]
      exact SwapProd.ext h₁ h₂) h,
     fun ⟨u, v⟩ ↦ by
      obtain ⟨a, rfl⟩ := quotO_mk_surj U m u; obtain ⟨b, rfl⟩ := quotO_mk_surj U m v
      exact ⟨QuotOE.mk U m (eO.symm ⟨a, b⟩), Prod.ext
        (by change QuotO.mk U m (eO (eO.symm ⟨a, b⟩)).fst = _; rw [eO.apply_symm_apply])
        (by change QuotO.mk U m (eO (eO.symm ⟨a, b⟩)).snd = _; rw [eO.apply_symm_apply])⟩⟩
  have hnorm : ∀ z : QuotOE U m, QuotOE.normQuot U m z = (eQ z).1 * (eQ z).2 := fun z ↦ by
    obtain ⟨a, rfl⟩ := quotOE_mk_surj U m z
    have hna : U.quadNormInt a = (eO a).fst * (eO a).snd := by
      simpa [AlgEquivClass.commutes, map_mul, map_star] using
        congrArg (fun w ↦ (eO w).fst) (U.algebraMap_O_OE_quadNormInt a)
    change QuotO.mk U m (U.quadNormInt a) = QuotO.mk U m (eO a).fst * QuotO.mk U m (eO a).snd
    rw [hna, map_mul]
  have hsum : ∑ z : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m z) = (U.resCard : ℂ) ^ m := by
    rw [Fintype.sum_equiv eQ _ (fun p ↦ ψ.quotChar m (p.1 * p.2)) (fun z ↦ by rw [hnorm]),
      Fintype.sum_prod_type]
    have hinner : ∀ x : QuotO U m,
        ∑ y : QuotO U m, ψ.quotChar m (x * y) = if x = 0 then (U.resCard : ℂ) ^ m else 0 :=
      fun x ↦ by
        obtain ⟨a, rfl⟩ := quotO_mk_surj U m x
        have h := ψ.sum_quotO_eq_ite m a; rw [finsum_eq_sum_of_fintype] at h
        have hiff : U.ϖ ^ m ∣ a ↔ QuotO.mk U m a = 0 := by
          change U.ϖ ^ m ∣ a ↔ Ideal.Quotient.mk (Ideal.span {U.ϖ ^ m}) a = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        simpa [hiff] using h
    simp [hinner]
  rw [hsum, zpow_neg_two_mul, Int.cast_one, one_mul, inv_pow, two_mul, pow_add, mul_inv]
  field_simp [show (U.resCard : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr U.resCard_pos.ne']

private theorem normQuot_units_surj (U : UnramifiedQuadEtale O F O_E E) (m : ℕ) :
    Function.Surjective (Units.map (QuotOE.normQuot U (m + 1))) := fun u ↦ by
  obtain ⟨a, ha⟩ := quotO_mk_surj U (m + 1) (u : QuotO U (m + 1))
  have ha_unit : IsUnit a := by
    have hndvd : ¬ U.ϖ ∣ a := (isUnit_dvr_quot_iff U.hϖ m a).mp (by
      change IsUnit (QuotO.mk U (m + 1) a); rw [ha]; exact u.isUnit)
    by_contra hnu; exact hndvd (Ideal.mem_span_singleton.mp
      (U.hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu))
  rcases ha_unit with ⟨ua, hua⟩; rcases U.norm_surj_units ua with ⟨w, hw⟩
  refine ⟨Units.map (QuotOE.mk U (m + 1)).toMonoidHom w, Units.ext ?_⟩
  change QuotOE.normQuot U (m + 1) (QuotOE.mk U (m + 1) (w : O_E)) = (u : QuotO U (m + 1))
  rw [QuotOE.normQuot_mk, hw, hua, ha]

private theorem inert_not_isUnit_quotOE_succ_iff (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) (m : ℕ) (z : QuotOE U (m + 1)) :
    ¬ IsUnit z ↔ z ∈ Set.range (QuotOE.embed U m) := by
  let _ := U.inert_isDomain hinert; let _ := U.inert_dvr hinert
  obtain ⟨a, rfl⟩ := quotOE_mk_surj U (m + 1) z
  have hiu : ¬ IsUnit (QuotOE.mk U (m + 1) a) ↔ algebraMap O O_E U.ϖ ∣ a := by
    change ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap O O_E (U.ϖ ^ (m + 1))}) a) ↔ _
    rw [map_pow]; simpa only [not_not] using (isUnit_dvr_quot_iff (U.inert_irr hinert) m a).not
  rw [hiu]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨QuotOE.mk U m b, by rw [QuotOE.embed_mk, hb]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := quotOE_mk_surj U m y; rw [QuotOE.embed_mk] at hy
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy.symm) with ⟨c, hc⟩
  simpa using dvd_add
    (dvd_trans (map_dvd (algebraMap O O_E) (dvd_pow_self U.ϖ (Nat.succ_ne_zero m))) ⟨c, hc⟩)
    (dvd_mul_right (algebraMap O O_E U.ϖ) b)

private theorem normGaussSum_inert_one (ψ : UnramifiedAddChar U) (hinert : U.quadSign = -1) :
    ∀ m : ℕ, (U.resCard : ℂ) ^ (-(2 * (m : ℤ))) *
        ∑ᶠ z : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m z) =
      ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ m := by
  classical
  let _ := U.inert_isDomain hinert; let _ := U.inert_dvr hinert
  have hq : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  have hsub0_E : Subsingleton (QuotOE U 0) := by
    change Subsingleton (O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ 0)})
    rw [pow_zero, map_one, Ideal.span_singleton_one]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  have hsub0_O : Subsingleton (QuotO U 0) := by
    change Subsingleton (O ⧸ Ideal.span {U.ϖ ^ 0})
    rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      let _ := Fintype.ofFinite (QuotOE U 0); rw [finsum_eq_sum_of_fintype]
      have hsum : ∑ z : QuotOE U 0, ψ.quotChar 0 (QuotOE.normQuot U 0 z) = 1 := by
        rw [Fintype.sum_subsingleton _ 0, Subsingleton.elim (QuotOE.normQuot U 0 0) 0,
          AddChar.map_zero_eq_one]
      simp [hsum]
    | 1 =>
      let _ := Fintype.ofFinite (QuotOE U 1); let _ := Fintype.ofFinite (QuotOE U 1)ˣ
      let _ := Fintype.ofFinite (QuotO U 1)ˣ; rw [finsum_eq_sum_of_fintype, hinert]
      have hfiltE : Finset.univ.filter (fun z : QuotOE U 1 ↦ ¬ IsUnit z) = {0} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          inert_not_isUnit_quotOE_succ_iff U hinert 0]
        exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, Subsingleton.elim y 0, map_zero],
          fun h0 ↦ ⟨0, by rw [map_zero, h0]⟩⟩
      let f := Units.map (QuotOE.normQuot U 1); have hf := normQuot_units_surj U 0
      have hker : Nat.card f.ker = U.resCard + 1 := by
        have hfinE : Finite (O_E ⧸ Ideal.span {(algebraMap O O_E U.ϖ) ^ 1}) := by
          rw [← map_pow]; exact U.finite_quot_OE_pow 1
        have hcardE : Nat.card (QuotOE U 1)ˣ = U.resCard ^ 2 - 1 := by
          have h := @card_units_dvr_quot_one O_E _ _ _ _ (U.inert_irr hinert) hfinE
          rw [← map_pow] at h
          change Nat.card (O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ 1)})ˣ = _
          rw [h, U.card_quot_OE_pow 1, mul_one]
        have hcardO : Nat.card (QuotO U 1)ˣ = U.resCard - 1 := by
          have h := @card_units_dvr_quot_one O _ _ _ _ U.hϖ (U.finite_quot_O_pow 1)
          change Nat.card (O ⧸ Ideal.span {U.ϖ ^ 1})ˣ = _; rw [h, U.card_quot_O_pow 1, pow_one]
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
        have := U.two_le_resCard
        rw [hcardE, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv,
          hcardO, show U.resCard ^ 2 - 1 = (U.resCard - 1) * (U.resCard + 1) by
            zify [show 1 ≤ U.resCard ^ 2 by nlinarith, show 1 ≤ U.resCard by omega]; ring] at hlag
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < U.resCard - 1) hlag.symm
      have husum : ∑ u : (QuotOE U 1)ˣ, ψ.quotChar 1 (QuotOE.normQuot U 1 (u : QuotOE U 1)) =
          -((U.resCard : ℂ) + 1) := by
        have h1 := sum_comp_surj_mul f hf (fun v : (QuotO U 1)ˣ ↦ ψ.quotChar 1 (v : QuotO U 1))
        have h2 := ψ.sum_quotO_units_eq (m := 1) le_rfl
        rw [finsum_eq_sum_of_fintype] at h2; simp only [↓reduceIte] at h2
        rw [h2, hker, Nat.cast_add, Nat.cast_one, mul_neg_one] at h1; exact h1
      rw [(Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (QuotOE U 1))
        (fun z ↦ IsUnit z) (fun z ↦ ψ.quotChar 1 (QuotOE.normQuot U 1 z))).symm,
        sum_filter_isUnit_eq_units, husum, hfiltE, Finset.sum_singleton,
        show QuotOE.normQuot U 1 0 = 0 from QuotOE.ofQuotO_injective U 1 (by simp),
        AddChar.map_zero_eq_one, zpow_neg_two_mul]; push_cast; field_simp [hq]; ring
    | m + 2 =>
      let _ := Fintype.ofFinite (QuotOE U (m + 2)); let _ := Fintype.ofFinite (QuotOE U (m + 2))ˣ
      let _ := Fintype.ofFinite (QuotO U (m + 2))ˣ; let _ := Fintype.ofFinite (QuotOE U (m + 1))
      let _ := Fintype.ofFinite (QuotOE U m); rw [finsum_eq_sum_of_fintype]
      have hpartu : ∑ u : (QuotOE U (m + 2))ˣ,
          ψ.quotChar (m + 2) (QuotOE.normQuot U (m + 2) (u : QuotOE U (m + 2))) = 0 := by
        have h1 := sum_comp_surj_mul (Units.map (QuotOE.normQuot U (m + 2)))
          (normQuot_units_surj U (m + 1))
          (fun v : (QuotO U (m + 2))ˣ ↦ ψ.quotChar (m + 2) (v : QuotO U (m + 2)))
        have h2 := ψ.sum_quotO_units_eq (m := m + 2) (by omega)
        rw [finsum_eq_sum_of_fintype] at h2; simp only [show m + 2 ≠ 1 by omega, ↓reduceIte] at h2
        rw [h2, mul_zero] at h1; exact h1
      have hbij : ∑ z ∈ Finset.univ.filter (fun z : QuotOE U (m + 2) ↦ ¬ IsUnit z),
          ψ.quotChar (m + 2) (QuotOE.normQuot U (m + 2) z) = ∑ y : QuotOE U (m + 1),
            ψ.quotChar m (QuotOE.normQuot U m ((QuotOE.projLe U (Nat.le_succ m)).toAddMonoidHom y))
          := by
        symm; exact Finset.sum_nbij (fun y : QuotOE U (m + 1) ↦ QuotOE.embed U (m + 1) y)
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (inert_not_isUnit_quotOE_succ_iff U hinert (m + 1) _).mpr ⟨y, rfl⟩⟩)
          (fun _ _ _ _ h ↦ QuotOE.embed_injective U (m + 1) h)
          (fun z hz ↦ by
            rcases (inert_not_isUnit_quotOE_succ_iff U hinert (m + 1) z).mp
              (Finset.mem_filter.mp hz).2 with ⟨y, rfl⟩; exact ⟨y, Finset.mem_univ _, rfl⟩)
          (fun y _ ↦ by
            obtain ⟨a, rfl⟩ := quotOE_mk_surj U (m + 1) y
            change ψ.quotChar m
              (QuotOE.normQuot U m (QuotOE.projLe U _ (QuotOE.mk U (m + 1) a))) = _
            rw [QuotOE.projLe_mk, QuotOE.embed_mk, QuotOE.normQuot_mk, QuotOE.normQuot_mk,
              map_mul, U.quadNormInt_algebraMap, UnramifiedAddChar.quotChar_mk,
              UnramifiedAddChar.quotChar_mk,
              show U.ϖ ^ (m + 2) = U.ϖ ^ 2 * U.ϖ ^ m by rw [← pow_add, add_comm],
              map_mul, map_mul, mul_div_mul_left _ _ (alg_pow_varpi_ne_zero U 2)])
      have hcomp := sum_comp_surj_add (QuotOE.projLe U (Nat.le_succ m)).toAddMonoidHom
        (QuotOE.projLe_surjective U (Nat.le_succ m))
        (fun w : QuotOE U m ↦ ψ.quotChar m (QuotOE.normQuot U m w))
      have hker := card_ker_projLe U (Nat.le_succ m)
      rw [show m.succ - m = 1 by omega, mul_one] at hker
      have hih := ih m (by omega); rw [finsum_eq_sum_of_fintype] at hih
      rw [(Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (QuotOE U (m + 2)))
        (fun z ↦ IsUnit z) (fun z ↦ ψ.quotChar (m + 2) (QuotOE.normQuot U (m + 2) z))).symm,
        sum_filter_isUnit_eq_units, hpartu, zero_add, hbij, hcomp, hker, Nat.cast_pow,
        show (U.resCard : ℂ) ^ (-(2 * ((m + 2 : ℕ) : ℤ))) *
            ((U.resCard : ℂ) ^ 2 * ∑ w : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m w)) =
            ((U.resCard : ℂ)⁻¹) ^ 2 * ((U.resCard : ℂ) ^ (-(2 * (m : ℤ))) *
              ∑ w : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m w)) by
          rw [zpow_neg_two_mul, zpow_neg_two_mul, inv_pow,
            show (U.resCard : ℂ) ^ (2 * (m + 2)) =
              (U.resCard : ℂ) ^ 2 * (U.resCard : ℂ) ^ 2 * (U.resCard : ℂ) ^ (2 * m) by
              rw [← pow_add, ← pow_add]; congr 1; ring]; field_simp [hq],
        hih, hinert]; push_cast; rw [pow_add]; ring

/-- **Exact 1-variable norm Gauss sum** over `QuotOE U e` (valid in both split and inert cases,
all residue characteristics including `2`). -/
theorem normGaussSum_quotOE (ψ : UnramifiedAddChar U) (e : ℕ) (a : O) [Decidable (a = 0)] :
    (U.resCard : ℂ) ^ (-(2 * (e : ℤ))) *
        ∑ᶠ z : QuotOE U e, ψ.quotChar e (QuotO.mk U e a * QuotOE.normQuot U e z) =
      ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ (if a = 0 then 0 else e - min (valO U a) e) := by
  let _ := Fintype.ofFinite (QuotOE U e); rw [finsum_eq_sum_of_fintype]
  have hq : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  by_cases hdvd : U.ϖ ^ e ∣ a
  · have ha0 : QuotO.mk U e a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    have hexp : (if a = 0 then 0 else e - min (valO U a) e) = 0 := by
      split_ifs with ha
      · rfl
      · rw [min_eq_right ((pow_varpi_dvd_iff_le_valO U ha e).mp hdvd), Nat.sub_self]
    simp only [ha0, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, QuotOE.card, Nat.cast_pow, hexp,
      pow_zero, zpow_neg_two_mul]; exact inv_mul_cancel₀ (pow_ne_zero _ hq)
  · have ha : a ≠ 0 := fun h ↦ hdvd (h ▸ dvd_zero _)
    obtain ⟨k, u, hau⟩ := exists_unit_mul_pow_varpi U ha
    have hk : valO U a = k := (valO_eq_iff U ha k).mpr ⟨u, hau⟩
    have hlt : k ≤ e := by
      have : ¬ e ≤ valO U a := fun hle ↦ hdvd ((pow_varpi_dvd_iff_le_valO U ha e).mpr hle); omega
    simp only [ha, ↓reduceIte, hk, min_eq_left hlt]; set m : ℕ := e - k; have hme := Nat.sub_le e k
    obtain ⟨w, hw⟩ := U.norm_surj_units u⁻¹
    let wq : (QuotOE U e)ˣ := Units.map (QuotOE.mk U e).toMonoidHom w
    let eMul : QuotOE U e ≃ QuotOE U e :=
      ⟨fun z ↦ (wq : QuotOE U e) * z, fun z ↦ ((wq⁻¹ : (QuotOE U e)ˣ) : QuotOE U e) * z,
       fun z ↦ by simp [← mul_assoc], fun z ↦ by simp [← mul_assoc]⟩
    have hchange : ∑ z : QuotOE U e, ψ.quotChar e (QuotO.mk U e a * QuotOE.normQuot U e z) =
        ∑ z : QuotOE U e, ψ.quotChar e (QuotO.mk U e (U.ϖ ^ k) * QuotOE.normQuot U e z) := by
      symm; refine Fintype.sum_equiv eMul _ _ fun z ↦ congrArg (ψ.quotChar e) ?_
      have hnw : QuotOE.normQuot U e (wq : QuotOE U e) = QuotO.mk U e ((u⁻¹ : Oˣ) : O) := by
        change QuotOE.normQuot U e (QuotOE.mk U e (w : O_E)) = _; rw [QuotOE.normQuot_mk, hw]
      change QuotO.mk U e (U.ϖ ^ k) * QuotOE.normQuot U e z =
        QuotO.mk U e a * QuotOE.normQuot U e ((wq : QuotOE U e) * z)
      rw [map_mul, hnw, hau, map_mul]
      calc QuotO.mk U e (U.ϖ ^ k) * QuotOE.normQuot U e z
          = QuotO.mk U e ((u : O) * ((u⁻¹ : Oˣ) : O)) *
              (QuotO.mk U e (U.ϖ ^ k) * QuotOE.normQuot U e z) := by
                rw [Units.mul_inv, map_one, one_mul]
        _ = _ := by rw [map_mul]; ring
    rw [hchange]; let _ := Fintype.ofFinite (QuotOE U m)
    have hred : ∀ z : QuotOE U e,
        ψ.quotChar e (QuotO.mk U e (U.ϖ ^ k) * QuotOE.normQuot U e z) =
          ψ.quotChar m (QuotOE.normQuot U m ((QuotOE.projLe U hme).toAddMonoidHom z)) := fun z ↦ by
      obtain ⟨x, rfl⟩ := quotOE_mk_surj U e z
      change _ = ψ.quotChar m (QuotOE.normQuot U m (QuotOE.projLe U hme (QuotOE.mk U e x)))
      rw [QuotOE.projLe_mk, QuotOE.normQuot_mk, QuotOE.normQuot_mk, ← map_mul,
        UnramifiedAddChar.quotChar_mk, UnramifiedAddChar.quotChar_mk,
        show U.ϖ ^ e = U.ϖ ^ k * U.ϖ ^ m by rw [← pow_add, Nat.add_sub_of_le hlt],
        map_mul, map_mul, mul_div_mul_left _ _ (alg_pow_varpi_ne_zero U k)]
    simp_rw [hred]
    have hcomp := sum_comp_surj_add (QuotOE.projLe U hme).toAddMonoidHom
      (QuotOE.projLe_surjective U hme) (fun w : QuotOE U m ↦ ψ.quotChar m (QuotOE.normQuot U m w))
    have hker := card_ker_projLe U hme; rw [show e - m = k by omega] at hker
    have hnorm1 : (U.resCard : ℂ) ^ (-(2 * (m : ℤ))) *
        ∑ w : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m w) =
        ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ m := by
      rw [← finsum_eq_sum_of_fintype]
      exact U.quadSign_eq.elim (fun hs ↦ normGaussSum_split_one ψ hs m)
        (fun hi ↦ normGaussSum_inert_one ψ hi m)
    rw [hcomp, hker, Nat.cast_pow, show (U.resCard : ℂ) ^ (-(2 * (e : ℤ))) *
        ((U.resCard : ℂ) ^ (2 * k) * ∑ w : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m w)) =
        (U.resCard : ℂ) ^ (-(2 * (m : ℤ))) *
          ∑ w : QuotOE U m, ψ.quotChar m (QuotOE.normQuot U m w) by
      rw [zpow_neg_two_mul, zpow_neg_two_mul, show (U.resCard : ℂ) ^ (2 * e) =
        (U.resCard : ℂ) ^ (2 * k) * (U.resCard : ℂ) ^ (2 * m) by rw [← pow_add]; congr 1; omega]
      field_simp [hq], hnorm1]

/-- **Exact Hermitian matrix norm Gauss sum**: for all `e, k, n : ℕ` and `R : HermQuot U e n`,
$$q^{-2nke} \sum_{X \in M_{k \times n}(\mathcal{O}_{E,e})} \psi_e(-\mathrm{Tr}(X^H X R))
  = (\epsilon q^{-1})^{k \cdot d_e(R)}.$$ -/
theorem hermMatrixGaussSum (ψ : UnramifiedAddChar U) (e k : ℕ) {n : ℕ} (R : HermQuot U e n) :
    ((U.resCard : ℂ) ^ (2 * n * k * e))⁻¹ *
        ∑ᶠ X : Matrix (Fin k) (Fin n) (QuotOE U e), ψ.hermQuotPairNeg e (Xᴴ * X) R =
      ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ (k * denomExpQuot U R.1) := by
  classical
  let _ := Fintype.ofFinite (QuotOE U e); rw [finsum_eq_sum_of_fintype]
  obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_quot U R
  let gq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g
  let D := (Matrix.diagonal fun i ↦ algebraMap O O_E (d i)).map (QuotOE.mk U e)
  have hD_eq : D = Matrix.diagonal fun i ↦ QuotOE.ofQuotO U e (QuotO.mk U e (d i)) := by
    ext i j; simp only [D, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  let eMat : Matrix (Fin k) (Fin n) (QuotOE U e) ≃ Matrix (Fin k) (Fin n) (QuotOE U e) :=
    ⟨fun X ↦ X * gq.valᴴ, fun X ↦ X * gq.invᴴ,
     fun X ↦ by dsimp only; rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, gq.inv_val,
       Matrix.conjTranspose_one, Matrix.mul_one],
     fun X ↦ by dsimp only; rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, gq.val_inv,
       Matrix.conjTranspose_one, Matrix.mul_one]⟩
  have hchange : ∑ X : Matrix (Fin k) (Fin n) (QuotOE U e), ψ.hermQuotPairNeg e (Xᴴ * X) R =
      ∑ X : Matrix (Fin k) (Fin n) (QuotOE U e),
        ∏ i : Fin n, ∏ j : Fin k,
          ψ.quotChar e (QuotO.mk U e (-d i) * QuotOE.normQuot U e (X j i)) := by
    let hgH : GL (Fin n) (QuotOE U e) := ⟨gq.valᴴ, gq.invᴴ,
      by rw [← Matrix.conjTranspose_mul, gq.inv_val, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, gq.val_inv, Matrix.conjTranspose_one]⟩
    symm; refine Fintype.sum_equiv eMat _ _ fun X ↦ ?_
    have hX : (eMat X)ᴴ * (eMat X) = hgH.valᴴ * (Xᴴ * X) * hgH.val := by
      change (X * gq.valᴴ)ᴴ * (X * gq.valᴴ) = gq.valᴴᴴ * (Xᴴ * X) * gq.valᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Xᴴ, ← Matrix.mul_assoc]
    have htr : hermQuotTrace U ((eMat X)ᴴ * eMat X) R.1 =
        ∑ i : Fin n, ∑ j : Fin k, QuotO.mk U e (d i) * QuotOE.normQuot U e (X j i) := by
      rw [hX, hermQuotTrace_conj_gl U hgH (Matrix.isHermitian_conjTranspose_mul_self X)
        ((mem_hermQuotAddSubgroup U e n R.1).mp R.2),
        show hgH.val * R.1 * hgH.valᴴ = D by
          change gq.valᴴ * R.1 * gq.valᴴᴴ = D; rw [Matrix.conjTranspose_conjTranspose]; exact hdiag,
        hD_eq, hermQuotTrace_gram_diagonal]
    dsimp only [UnramifiedAddChar.hermQuotPairNeg]
    rw [htr, ← Finset.sum_neg_distrib, addChar_map_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, addChar_map_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_neg, neg_mul]
  let eProd : Matrix (Fin k) (Fin n) (QuotOE U e) ≃ (Fin n × Fin k → QuotOE U e) :=
    ⟨fun X p ↦ X p.2 p.1, fun f ↦ Matrix.of fun j i ↦ f (i, j),
     fun _ ↦ Matrix.ext fun _ _ ↦ rfl, fun _ ↦ funext fun _ ↦ rfl⟩
  rw [hchange, Fintype.sum_equiv eProd _ (fun f ↦ ∏ p : Fin n × Fin k,
      ψ.quotChar e (QuotO.mk U e (-d p.1) * QuotOE.normQuot U e (f p)))
      (fun X ↦ by rw [Fintype.prod_prod_type]; rfl),
    (Fintype.prod_sum (fun (p : Fin n × Fin k) (z : QuotOE U e) ↦
      ψ.quotChar e (QuotO.mk U e (-d p.1) * QuotOE.normQuot U e z))).symm,
    Fintype.prod_prod_type,
    show ((U.resCard : ℂ) ^ (2 * n * k * e))⁻¹ =
        ∏ _i : Fin n, ∏ _j : Fin k, (U.resCard : ℂ) ^ (-(2 * (e : ℤ))) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul, zpow_neg_two_mul, inv_pow, ← pow_mul]
      congr 2; ring,
    ← Finset.prod_mul_distrib]
  have hinner : ∀ i : Fin n,
      (∏ _j : Fin k, (U.resCard : ℂ) ^ (-(2 * (e : ℤ)))) *
        (∏ _j : Fin k,
          ∑ z : QuotOE U e, ψ.quotChar e (QuotO.mk U e (-d i) * QuotOE.normQuot U e z)) =
      ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^
        (k * (if d i = 0 then 0 else e - min (valO U (d i)) e)) := fun i ↦ by
    rw [← Finset.prod_mul_distrib]
    have hg1 := normGaussSum_quotOE ψ e (-d i)
    rw [finsum_eq_sum_of_fintype, neg_eq_zero, valO_neg U (d i)] at hg1
    simp_rw [hg1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm _ k]
  simp_rw [hinner, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  congr 2; rw [← denomExpQuot_diagonal U e d, ← hdiag, denomExpQuot_conj_gl]

/-! ### Section 5: Representation Densities and the Kitaoka–Shimura Identity -/

/-- Number of representations of `B` mod `ϖ^e` by the standard Hermitian form of rank `k`. -/
noncomputable def repCount (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : ℕ :=
  Nat.card { X : Matrix (Fin k) (Fin n) (QuotOE U e) // Xᴴ * X = B.map (QuotOE.mk U e) }

/-- Normalized local representation density of `B` mod `ϖ^e`. -/
noncomputable def repDensity (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : ℂ :=
  ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) * (repCount U e k B : ℂ)

theorem repCount_def (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : repCount U e k B =
      Nat.card { X : Matrix (Fin k) (Fin n) (QuotOE U e) // Xᴴ * X = B.map (QuotOE.mk U e) } := by
  rfl

theorem repDensity_def (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : repDensity U e k B =
      ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
        (repCount U e k B : ℂ) := by rfl

theorem repCount_conj_gl (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (g : GL (Fin n) O_E) (B : Matrix (Fin n) (Fin n) O_E) :
    repCount U e k (g.valᴴ * B * g.val) = repCount U e k B := by
  let gq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g
  have hB : (g.valᴴ * B * g.val).map (QuotOE.mk U e) =
      gq.valᴴ * B.map (QuotOE.mk U e) * gq.val := by rw [Matrix.map_mul, Matrix.map_mul]; rfl
  exact Nat.card_congr
    ⟨fun ⟨X, hX⟩ ↦ ⟨X * gq.inv, by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, hB,
          ← Matrix.mul_assoc gq.invᴴ, gl_conj_cancel_left]⟩,
     fun ⟨X, hX⟩ ↦ ⟨X * gq.val, by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, ← Matrix.mul_assoc,
          hX, hB]⟩,
     fun _ ↦ Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, gq.inv_val, Matrix.mul_one]),
     fun _ ↦ Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, gq.val_inv, Matrix.mul_one])⟩

theorem repDensity_conj_gl (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (g : GL (Fin n) O_E) (B : Matrix (Fin n) (Fin n) O_E) :
    repDensity U e k (g.valᴴ * B * g.val) = repDensity U e k B := by
  simp only [repDensity, repCount_conj_gl]

/-- **Exact Kitaoka–Shimura representation-density identity**: for all `e, k, n : ℕ` and every
integral Hermitian matrix `B` (both split and inert cases, all residue characteristics),
$$\alpha_e(I_k, B) = b_{v, e}\!\left(B; (\epsilon q^{-1})^k\right).$$ -/
theorem repDensity_eq_truncSiegelSeries (ψ : UnramifiedAddChar U) (e k : ℕ) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    repDensity U e k B =
      truncSiegelSeries ψ e B (((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k) := by
  classical
  let _ := Fintype.ofFinite (QuotOE U e); let _ := Fintype.ofFinite (HermQuot U e n)
  have hBm := isHermitian_map_quotOE U e hB
  have horth : ∀ X : Matrix (Fin k) (Fin n) (QuotOE U e),
      ∑ R : HermQuot U e n, ψ.hermQuotPair e B R * ψ.hermQuotPairNeg e (Xᴴ * X) R =
        if Xᴴ * X = B.map (QuotOE.mk U e) then (U.resCard : ℂ) ^ (n ^ 2 * e) else 0 := fun X ↦ by
    have hX := Matrix.isHermitian_conjTranspose_mul_self X
    have h1 := sum_hermQuotPair_eq_ite ψ e (hBm.sub hX); rw [finsum_eq_sum_of_fintype] at h1
    have hterm : ∀ R : HermQuot U e n,
        ψ.hermQuotPair e B R * ψ.hermQuotPairNeg e (Xᴴ * X) R =
          ψ.quotChar e (hermQuotTrace U (B.map (QuotOE.mk U e) - Xᴴ * X) R.1) := fun R ↦ by
      dsimp only [UnramifiedAddChar.hermQuotPair, UnramifiedAddChar.hermQuotPairNeg]
      rw [← AddChar.map_add_eq_mul,
        hermQuotTrace_sub_left U hBm hX ((mem_hermQuotAddSubgroup U e n R.1).mp R.2),
        sub_eq_add_neg]
    simp_rw [hterm, h1, sub_eq_zero, eq_comm]
  have hcount : ((U.resCard : ℂ) ^ (n ^ 2 * e)) * (repCount U e k B : ℂ) =
      ∑ X : Matrix (Fin k) (Fin n) (QuotOE U e),
        ∑ R : HermQuot U e n, ψ.hermQuotPair e B R * ψ.hermQuotPairNeg e (Xᴴ * X) R := by
    simp_rw [horth, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]; congr 1
    dsimp only [repCount]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only [repDensity, truncSiegelSeries]
  rw [finsum_eq_sum_of_fintype, div_mul_eq_mul_div, div_eq_inv_mul, hcount, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  have hg := hermMatrixGaussSum ψ e k R; rw [finsum_eq_sum_of_fintype] at hg; rw [hg, ← pow_mul]

/-- Asymptotic Kitaoka–Shimura identity: for `n^2 < k`, the local representation density
`repDensity U e k B` converges as `e → ∞` to `localSiegelSeries ψ B ((ε q⁻¹)^k)`. -/
theorem tendsto_repDensity_localSiegelSeries (ψ : UnramifiedAddChar U) {k n : ℕ} (hk : n ^ 2 < k)
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    Filter.Tendsto (fun e ↦ repDensity U e k B) Filter.atTop
      (nhds (localSiegelSeries ψ (B.map (algebraMap O_E E))
        (((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k))) := by
  have hT : ‖((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k‖ * (U.resCard : ℝ) ^ (n ^ 2) < 1 := by
    have hsign : ‖(U.quadSign : ℂ)‖ = 1 := by rcases U.quadSign_eq with h | h <;> simp [h]
    have hq_gt : (1 : ℝ) < (U.resCard : ℝ) := by
      exact_mod_cast (show 1 < U.resCard by have := U.two_le_resCard; omega)
    rw [norm_pow, norm_mul, hsign, one_mul, norm_inv, Complex.norm_natCast, inv_pow,
      inv_mul_lt_iff₀ (pow_pos (Nat.cast_pos.mpr U.resCard_pos) k), mul_one]
    exact pow_lt_pow_right₀ hq_gt hk
  rw [show (fun e ↦ repDensity U e k B) =
      (fun e ↦ truncSiegelSeries ψ e B (((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k)) from
    funext fun e ↦ repDensity_eq_truncSiegelSeries ψ e k hB]
  exact tendsto_truncSiegelSeries_localSiegelSeries ψ hB hT

end LocalHermitianSiegel

end UnitarySiegel
