/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction
public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

import PaperLib.Algebra.KTheory.BassMilnorSerre.WhiteheadMennicke
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Full-Level Mennicke Characters, Tame Local Decomposition, and Ray-Class Factorization

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the local-to-global character decomposition of `SL_N(𝓞 K) ⧸ elemSubgroup N (𝓞 K)` (`4 ≤ N`) into
prime-order cyclic targets `Multiplicative (ZMod p)`:

1. **Prime-Order Quotient Detection (`exists_prime_hom_of_nontrivial`)**:
   uses Cauchy's theorem and `ZMod p`-vector space bases to detect any nontrivial finite
   commutative group via a nontrivial homomorphism `G →* Multiplicative (ZMod p)` for a prime `p`.
2. **Full-Level Mennicke Symbol Calculus (`mennickeChar`, `mennickeChar_symm`,
   `mennickeChar_mul_left`, `mennickeChar_mul_right`)**:
   combines `WhiteheadMennicke.mennicke_row_mul_mod_elem` with the elementary Weyl matrix
   `W = e_{01}(-1) e_{10}(1) e_{01}(-1)` to prove symmetry, bimultiplicativity, congruence shift
   invariance, and global unit vanishing at full level `I = ⊤`.
3. **CRT Tame Local Characters and `RayClassGroup` Factorization (`localMennickeChar`,
   `localMennickeChar_eq_one_of_natCast_mem`, `mennickeChar_eq_prod_local`, `mennickeRayHom`)**:
   extracts tame residue characters `μ_v : (𝓞 K ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod p)` vanishing
   at all `v ∣ p`, proves the prime-ideal factorization formula
   `[b, a]_ψ = ∏_v μ_v(b mod v)^{ord_v(a)}`, and descends `I ↦ ∏_v μ_v(b mod v)^{ord_v(I)}` to
   `RayClassGroup 𝔪_b` (`𝔪_b = (Ideal.span {b}, ∅)`) via `idealClassLift`.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField UniqueFactorizationMonoid
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open TauCeti.GlobalNumberFields
open scoped BigOperators commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.MennickeRayChar

/-! ### 1. Prime-Order Character Detection on Finite Commutative Groups -/

/-- Every nontrivial finite commutative group admits a nontrivial group homomorphism into
`Multiplicative (ZMod p)` for some prime `p` (`\label{prop:bms-mrc-prime-hom}`). -/
theorem exists_prime_hom_of_nontrivial {G : Type*} [CommGroup G] [Finite G]
    (hG : ∃ g : G, g ≠ 1) :
    ∃ (p : ℕ), p.Prime ∧ ∃ ψ : G →* Multiplicative (ZMod p), ∃ g : G, ψ g ≠ 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨g₀, hg₀⟩ := hG
  have hcard_gt : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨g₀, 1, hg₀⟩
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, hx₀_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  let powP : G →* G := powMonoidHom p
  have hx₀_ker : x₀ ∈ powP.ker := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hx₀_ord, pow_orderOf_eq_one]
  have hx₀_ne : (⟨x₀, hx₀_ker⟩ : powP.ker) ≠ 1 := by
    intro h1
    have hx1 : x₀ = 1 := congrArg Subtype.val h1
    rw [hx1, orderOf_one] at hx₀_ord
    exact hp.ne_one hx₀_ord.symm
  have hker_gt : 1 < Nat.card powP.ker :=
    (Finite.one_lt_card_iff_nontrivial (α := powP.ker)).mpr ⟨⟨⟨x₀, hx₀_ker⟩, 1, hx₀_ne⟩⟩
  have hcard_eq : Nat.card G = Nat.card powP.range * Nat.card powP.ker := by
    rw [← Subgroup.card_mul_index powP.ker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange powP).toEquiv, mul_comm]
  have hrng_lt : Nat.card powP.range < Nat.card G := by
    have hpos_rng : 0 < Nat.card powP.range := Nat.card_pos
    nlinarith
  have hrng_ne_top : powP.range ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.card_top] at hrng_lt
    exact lt_irrefl _ hrng_lt
  obtain ⟨y₀, hy₀_not⟩ : ∃ y₀ : G, y₀ ∉ powP.range := by
    by_contra hall
    push Not at hall
    exact hrng_ne_top (eq_top_iff.mpr fun y _ ↦ hall y)
  let Qp := G ⧸ powP.range
  have hbar_ne : (QuotientGroup.mk' powP.range y₀ : Qp) ≠ 1 := by
    rw [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hy₀_not
  have hexp : ∀ z : Additive Qp, p • z = 0 := fun z ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective powP.range (Additive.toMul z)
    change Additive.ofMul ((QuotientGroup.mk' powP.range g) ^ p) = 0
    rw [← map_pow, QuotientGroup.mk'_apply]
    have hgp : g ^ p ∈ powP.range := ⟨g, rfl⟩
    rw [(QuotientGroup.eq_one_iff (g ^ p)).mpr hgp]
    rfl
  let _ : Module (ZMod p) (Additive Qp) := AddCommGroup.zmodModule hexp
  let v₀ : Additive Qp := Additive.ofMul (QuotientGroup.mk' powP.range y₀)
  have hv₀_ne : v₀ ≠ 0 := hbar_ne
  let B := Module.Basis.ofVectorSpace (ZMod p) (Additive Qp)
  let f₀ := B.repr.toFun v₀
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦
    hv₀_ne (B.repr.injective (h0.trans B.repr.map_zero.symm))
  have hnot_all : ¬ ∀ idx, f₀ idx = 0 := fun hall ↦ hf₀_ne (Finsupp.ext hall)
  obtain ⟨idx, hidx⟩ := Classical.not_forall.mp hnot_all
  let linForm : Additive Qp →+ ZMod p :=
    (Finsupp.lapply (R := ZMod p) idx).toAddMonoidHom.comp B.repr.toAddEquiv.toAddMonoidHom
  have hlin_ne : linForm v₀ ≠ 0 := hidx
  let ψ : G →* Multiplicative (ZMod p) :=
    linForm.toMultiplicative.comp (QuotientGroup.mk' powP.range)
  exact ⟨p, hp, ψ, y₀, hlin_ne⟩

/-! ### 2. Full-Level Mennicke Symbol into Commutative Targets -/

private def sl2Transv01 {R : Type*} [CommRing R] (r : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  steinbergToSpecial 2 R (steinbergGenOf 2 R (by omega : (0 : Fin 2) ≠ 1) r)

private def sl2Transv10 {R : Type*} [CommRing R] (r : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  steinbergToSpecial 2 R (steinbergGenOf 2 R (by omega : (1 : Fin 2) ≠ 0) r)

private theorem sl2Transv01_val {R : Type*} [CommRing R] (r : R) :
    (sl2Transv01 r).1 = Matrix.of ![![1, r], ![0, 1]] := by
  rw [sl2Transv01, steinbergToSpecial_gen]
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.transvection]
    · simp [Matrix.transvection]
  · fin_cases j
    · simp [Matrix.transvection]
    · simp [Matrix.transvection]

private theorem sl2Transv10_val {R : Type*} [CommRing R] (r : R) :
    (sl2Transv10 r).1 = Matrix.of ![![1, 0], ![r, 1]] := by
  rw [sl2Transv10, steinbergToSpecial_gen]
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.transvection]
    · simp [Matrix.transvection]
  · fin_cases j
    · simp [Matrix.transvection]
    · simp [Matrix.transvection]

private theorem sl2Transv01_mem {R : Type*} [CommRing R] (r : R) :
    sl2Transv01 r ∈ elemSubgroup 2 R :=
  mem_elemSubgroup.mpr ⟨steinbergGenOf 2 R (by omega : (0 : Fin 2) ≠ 1) r, rfl⟩

private theorem sl2Transv10_mem {R : Type*} [CommRing R] (r : R) :
    sl2Transv10 r ∈ elemSubgroup 2 R :=
  mem_elemSubgroup.mpr ⟨steinbergGenOf 2 R (by omega : (1 : Fin 2) ≠ 0) r, rfl⟩

private def sl2Weyl {R : Type*} [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  sl2Transv01 (-1) * sl2Transv10 1 * sl2Transv01 (-1)

private theorem sl2Weyl_mem {R : Type*} [CommRing R] : sl2Weyl ∈ elemSubgroup 2 R :=
  (elemSubgroup 2 R).mul_mem
    ((elemSubgroup 2 R).mul_mem (sl2Transv01_mem (-1)) (sl2Transv10_mem 1))
    (sl2Transv01_mem (-1))

private theorem sl2Weyl_val {R : Type*} [CommRing R] :
    (sl2Weyl : Matrix.SpecialLinearGroup (Fin 2) R).1 = Matrix.of ![![0, -1], ![1, 0]] := by
  change (sl2Transv01 (-1)).1 * (sl2Transv10 1).1 * (sl2Transv01 (-1)).1 = _
  rw [sl2Transv01_val, sl2Transv10_val]
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem slPairEmbed_mem_elem {N : ℕ} (hN : 2 ≤ N) {R : Type*} [CommRing R]
    {A : Matrix.SpecialLinearGroup (Fin 2) R} (hA : A ∈ elemSubgroup 2 R) :
    slPairEmbed hN R A ∈ elemSubgroup N R := by
  rcases mem_elemSubgroup.mp hA with ⟨x, rfl⟩
  refine PresentedGroup.generated_by _ ((elemSubgroup N R).comap
    ((slPairEmbed hN R).comp (steinbergToSpecial 2 R))) (fun gen ↦ ?_) x
  change slPairEmbed hN R (steinbergToSpecial 2 R (PresentedGroup.of gen)) ∈ elemSubgroup N R
  let e : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
  let iN : Fin N := e (Sum.inl gen.row)
  let jN : Fin N := e (Sum.inl gen.col)
  have hijN : iN ≠ jN := fun h ↦ gen.neIdx (Sum.inl_injective (e.injective h))
  refine mem_elemSubgroup.mpr ⟨steinbergGenOf N R hijN gen.val, ?_⟩
  apply Subtype.ext
  rw [steinbergToSpecial_gen]
  have hgen2 : (steinbergToSpecial 2 R (PresentedGroup.of gen)).1 =
      1 + Matrix.single gen.row gen.col gen.val :=
    steinbergToSpecial_gen 2 R gen.neIdx gen.val
  change 1 + Matrix.single iN jN gen.val =
    Matrix.reindex e e (Matrix.fromBlocks (steinbergToSpecial 2 R (PresentedGroup.of gen)).1 0 0 1)
  rw [hgen2]
  ext a b
  obtain ⟨xa, rfl⟩ := e.surjective a
  obtain ⟨xb, rfl⟩ := e.surjective b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases xa with a0 | a1
  · rcases xb with b0 | b1
    · have hab : e (Sum.inl a0) = e (Sum.inl b0) ↔ a0 = b0 :=
        ⟨fun h ↦ Sum.inl_injective (e.injective h), fun h ↦ congrArg (e ∘ Sum.inl) h⟩
      by_cases hr : gen.row = a0
      · subst hr
        by_cases hc : gen.col = b0
        · subst hc
          simp [iN, jN, Matrix.one_apply, hab]
        · have hj : jN ≠ e (Sum.inl b0) := fun h ↦ hc (Sum.inl_injective (e.injective h))
          simp [Matrix.one_apply, hab, hc, hj]
      · have hi : iN ≠ e (Sum.inl a0) := fun h ↦ hr (Sum.inl_injective (e.injective h))
        simp [Matrix.one_apply, hab, hr, hi]
    · have hab : e (Sum.inl a0) ≠ e (Sum.inr b1) := fun h ↦ Sum.inl_ne_inr (e.injective h)
      have hj : jN ≠ e (Sum.inr b1) := fun h ↦ Sum.inl_ne_inr (e.injective h)
      simp [Matrix.one_apply_ne hab, hj]
  · rcases xb with b0 | b1
    · have hab : e (Sum.inr a1) ≠ e (Sum.inl b0) := fun h ↦ Sum.inr_ne_inl (e.injective h)
      have hi : iN ≠ e (Sum.inr a1) := fun h ↦ Sum.inl_ne_inr (e.injective h)
      simp [Matrix.one_apply_ne hab, hi]
    · have hi : iN ≠ e (Sum.inr a1) := fun h ↦ Sum.inl_ne_inr (e.injective h)
      have hab : e (Sum.inr a1) = e (Sum.inr b1) ↔ a1 = b1 :=
        ⟨fun h ↦ Sum.inr_injective (e.injective h), fun h ↦ congrArg (e ∘ Sum.inr) h⟩
      simp [Matrix.one_apply, hab, hi]

private def sl2FromCoprime {R : Type*} [CommRing R] (a b : R) (hcop : IsCoprime a b) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![a, b], ![-hcop.choose_spec.choose, hcop.choose]], by
    rw [Matrix.det_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hcop.choose_spec.choose_spec⟩

/-- Full-level `M`-valued Mennicke symbol `[b, a]_φ` associated to a homomorphism
`φ : Matrix.SpecialLinearGroup (Fin N) R →* M` killing `elemSubgroup N R`
(`\label{def:bms-mrc-mennicke}`). -/
def mennickeChar {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (a b : R) (hcop : IsCoprime a b) : M :=
  φ (slPairEmbed hN2 R (sl2FromCoprime a b hcop))

/-- Independence of the second row: any `A : SL_2(R)` with first row `(a, b)` evaluates to
`mennickeChar hN2 φ a b hcop` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_eq_of_row {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    {a b : R} (hcop : IsCoprime a b) (A : Matrix.SpecialLinearGroup (Fin 2) R)
    (h00 : A.1 0 0 = a) (h01 : A.1 0 1 = b) :
    mennickeChar hN2 φ a b hcop = φ (slPairEmbed hN2 R A) := by
  let B := sl2FromCoprime a b hcop
  have hB0 : B.1 0 0 = a := rfl
  have hB1 : B.1 0 1 = b := rfl
  have hdetA : a * A.1 1 1 - b * A.1 1 0 = 1 := by
    have hd := A.2
    rw [Matrix.det_fin_two, h00, h01] at hd
    exact hd
  have hdetB : a * B.1 1 1 - b * B.1 1 0 = 1 := by
    have hd := B.2
    rw [Matrix.det_fin_two, hB0, hB1] at hd
    exact hd
  let t : R := A.1 1 0 * B.1 1 1 - A.1 1 1 * B.1 1 0
  have hAB : A = sl2Transv10 t * B := by
    apply Subtype.ext
    change A.1 = (sl2Transv10 t).1 * B.1
    rw [sl2Transv10_val]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, hB0]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h01, hB1]
    · fin_cases j
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, hB0, t]
        linear_combination -A.1 1 0 * hdetB + B.1 1 0 * hdetA
      · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, hB1, t]
        linear_combination B.1 1 1 * hdetA - A.1 1 1 * hdetB
  rw [hAB, map_mul, map_mul, hφ _ (slPairEmbed_mem_elem hN2 (sl2Transv10_mem t)), one_mul]
  rfl

/-- Proof irrelevance and congruence in `(a, b)` for `mennickeChar`
(`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_congr {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    {a a' b b' : R} (hcop : IsCoprime a b) (hcop' : IsCoprime a' b')
    (ha : a = a') (hb : b = b') :
    mennickeChar hN2 φ a b hcop = mennickeChar hN2 φ a' b' hcop' := by
  subst ha hb
  exact mennickeChar_eq_of_row hN2 φ hφ hcop (sl2FromCoprime a b hcop') rfl rfl

/-- Left-slot shift invariance `[b + s * a, a] = [b, a]` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_add_mul_right_slot {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*}
    [CommRing R] [CommGroup M] (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    (a b s : R) (hcop : IsCoprime a b) :
    mennickeChar hN2 φ a (b + s * a)
      (let ⟨u, v, huv⟩ := hcop
       ⟨u - v * s, v, by linear_combination huv⟩) = mennickeChar hN2 φ a b hcop := by
  let B := sl2FromCoprime a b hcop
  let C := B * sl2Transv01 s
  have hC0 : C.1 0 0 = a := by
    change (B.1 * (sl2Transv01 s).1) 0 0 = a
    rw [sl2Transv01_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, B, sl2FromCoprime]
  have hC1 : C.1 0 1 = b + s * a := by
    change (B.1 * (sl2Transv01 s).1) 0 1 = b + s * a
    rw [sl2Transv01_val]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, B, sl2FromCoprime]
    ring
  rw [mennickeChar_eq_of_row hN2 φ hφ _ C hC0 hC1]
  dsimp only [C]
  rw [map_mul, map_mul, hφ _ (slPairEmbed_mem_elem hN2 (sl2Transv01_mem s)), mul_one]
  rfl

/-- Left-slot multiplicativity `[b₁ * b₂, a] = [b₁, a] * [b₂, a]` for `4 ≤ N` under `HasBassStab R`
(`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_mul_second {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    (a b₁ b₂ : R) (hcop₁ : IsCoprime a b₁) (hcop₂ : IsCoprime a b₂) :
    mennickeChar (by omega : 2 ≤ N) φ a (b₁ * b₂) (hcop₁.mul_right hcop₂) =
      mennickeChar (by omega : 2 ≤ N) φ a b₁ hcop₁ *
        mennickeChar (by omega : 2 ≤ N) φ a b₂ hcop₂ := by
  let A₁ := sl2FromCoprime a b₁ hcop₁
  let A₂ := sl2FromCoprime a b₂ hcop₂
  obtain ⟨A₃, hA3_0, hA3_1, hmem⟩ :=
    WhiteheadMennicke.mennicke_row_mul_mod_elem R hBass hN A₁ A₂ rfl
  have hA3_0' : A₃.1 0 0 = a := hA3_0
  have hA3_1' : A₃.1 0 1 = b₁ * b₂ := hA3_1
  rw [mennickeChar_eq_of_row (by omega : 2 ≤ N) φ hφ (hcop₁.mul_right hcop₂) A₃ hA3_0' hA3_1']
  have hrel := hφ _ hmem
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at hrel
  exact hrel.symm

/-- Elementary normalization `[b, 1] = 1` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_one_first {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (b : R) :
    mennickeChar hN2 φ 1 b isCoprime_one_left = 1 := by
  have h0 : (sl2Transv01 b).1 0 0 = 1 := by
    rw [sl2Transv01_val]
    rfl
  have h1 : (sl2Transv01 b).1 0 1 = b := by
    rw [sl2Transv01_val]
    rfl
  rw [mennickeChar_eq_of_row hN2 φ hφ isCoprime_one_left (sl2Transv01 b) h0 h1]
  exact hφ _ (slPairEmbed_mem_elem hN2 (sl2Transv01_mem b))

/-- Elementary Weyl normalization `[-1, a] = 1` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_neg_one_second {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (a : R) :
    mennickeChar hN2 φ a (-1) ⟨0, -1, by ring⟩ = 1 := by
  let C : Matrix.SpecialLinearGroup (Fin 2) R := sl2Transv01 a * sl2Weyl
  have hC0 : C.1 0 0 = a := by
    change ((sl2Transv01 a).1 * (sl2Weyl (R := R)).1) 0 0 = a
    rw [sl2Transv01_val, sl2Weyl_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hC1 : C.1 0 1 = -1 := by
    change ((sl2Transv01 a).1 * (sl2Weyl (R := R)).1) 0 1 = -1
    rw [sl2Transv01_val, sl2Weyl_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [mennickeChar_eq_of_row hN2 φ hφ ⟨0, -1, by ring⟩ C hC0 hC1]
  exact hφ _ (slPairEmbed_mem_elem hN2
    ((elemSubgroup 2 R).mul_mem (sl2Transv01_mem a) sl2Weyl_mem))

/-- **Full-level Mennicke symmetry**: `mennickeChar φ b a = mennickeChar φ a b` (`4 ≤ N`,
`HasBassStab R`) (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_symm {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (a b : R) (hcop : IsCoprime a b) :
    mennickeChar (by omega : 2 ≤ N) φ b a hcop.symm =
      mennickeChar (by omega : 2 ≤ N) φ a b hcop := by
  let A := sl2FromCoprime a b hcop
  let C : Matrix.SpecialLinearGroup (Fin 2) R := A * sl2Weyl
  have hC0 : C.1 0 0 = b := by
    change (A.1 * (sl2Weyl (R := R)).1) 0 0 = b
    rw [sl2Weyl_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, sl2FromCoprime]
  have hC1 : C.1 0 1 = -a := by
    change (A.1 * (sl2Weyl (R := R)).1) 0 1 = -a
    rw [sl2Weyl_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, sl2FromCoprime]
  have hcop_neg : IsCoprime b (-a) := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨v, -u, by linear_combination huv⟩
  have hweyl : mennickeChar (by omega : 2 ≤ N) φ b (-a) hcop_neg =
      mennickeChar (by omega : 2 ≤ N) φ a b hcop := by
    rw [mennickeChar_eq_of_row (by omega : 2 ≤ N) φ hφ hcop_neg C hC0 hC1]
    dsimp only [C]
    rw [map_mul, map_mul, hφ _ (slPairEmbed_mem_elem (by omega : 2 ≤ N) sl2Weyl_mem), mul_one]
    rfl
  have hneg_eq : (-1 : R) * a = -a := by ring
  have hcop_m1 : IsCoprime b (-1) := ⟨0, -1, by ring⟩
  have hmul := mennickeChar_mul_second hN hBass φ hφ b (-1) a hcop_m1 hcop.symm
  rw [mennickeChar_neg_one_second (by omega : 2 ≤ N) φ hφ b, one_mul,
    mennickeChar_congr (by omega : 2 ≤ N) φ hφ (hcop_m1.mul_right hcop.symm) hcop_neg rfl hneg_eq]
    at hmul
  exact hmul.symm.trans hweyl

/-- First-argument multiplicativity `mennickeChar φ (a₁ * a₂) b = mennickeChar φ a₁ b *
mennickeChar φ a₂ b` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_mul_first {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    (a₁ a₂ b : R) (hcop₁ : IsCoprime a₁ b) (hcop₂ : IsCoprime a₂ b) :
    mennickeChar (by omega : 2 ≤ N) φ (a₁ * a₂) b (hcop₁.mul_left hcop₂) =
      mennickeChar (by omega : 2 ≤ N) φ a₁ b hcop₁ *
        mennickeChar (by omega : 2 ≤ N) φ a₂ b hcop₂ := by
  rw [← mennickeChar_symm hN hBass φ hφ (a₁ * a₂) b,
    ← mennickeChar_symm hN hBass φ hφ a₁ b,
    ← mennickeChar_symm hN hBass φ hφ a₂ b]
  exact mennickeChar_mul_second hN hBass φ hφ b a₁ a₂ hcop₁.symm hcop₂.symm

/-- First-argument congruence invariance: if `a' - a ∈ Ideal.span {b}`, then
`mennickeChar φ a' b = mennickeChar φ a b` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_congr_first {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    {a a' b : R} (hcop : IsCoprime a b) (hcop' : IsCoprime a' b)
    (hmem : a' - a ∈ Ideal.span {b}) :
    mennickeChar (by omega : 2 ≤ N) φ a' b hcop' =
      mennickeChar (by omega : 2 ≤ N) φ a b hcop := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hmem
  have ha' : a' = a + t * b := by linear_combination ht
  rw [← mennickeChar_symm hN hBass φ hφ a' b, ← mennickeChar_symm hN hBass φ hφ a b]
  have hshift := mennickeChar_add_mul_right_slot (by omega : 2 ≤ N) φ hφ b a t hcop.symm
  exact (mennickeChar_congr (by omega : 2 ≤ N) φ hφ hcop'.symm _ rfl ha').trans hshift

/-- Second-argument congruence invariance: if `b' - b ∈ Ideal.span {a}`, then
`mennickeChar φ a b' = mennickeChar φ a b` (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_congr_second {N : ℕ} (hN2 : 2 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1)
    {a b b' : R} (hcop : IsCoprime a b) (hcop' : IsCoprime a b')
    (hmem : b' - b ∈ Ideal.span {a}) :
    mennickeChar hN2 φ a b' hcop' = mennickeChar hN2 φ a b hcop := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmem
  have hb' : b' = b + s * a := by linear_combination hs
  have hshift := mennickeChar_add_mul_right_slot hN2 φ hφ a b s hcop
  exact (mennickeChar_congr hN2 φ hφ hcop' _ rfl hb').trans hshift

/-- Vanishing on global units in either slot (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_unit_first {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (u : Rˣ) (b : R) :
    mennickeChar (by omega : 2 ≤ N) φ (u : R) b ⟨(u⁻¹ : Rˣ), 0, by simp⟩ = 1 := by
  have hmem : (1 : R) - (u : R) ∈ Ideal.span {b} ∨ True := Or.inr trivial
  have _ := hmem
  have hcop1 : IsCoprime (u : R) 1 := isCoprime_one_right
  have hdiv : (1 : R) - b ∈ Ideal.span {(u : R)} :=
    Ideal.mem_span_singleton.mpr ⟨(u⁻¹ : Rˣ) * (1 - b), by
      calc (1 : R) - b = 1 * (1 - b) := (one_mul _).symm
        _ = ((u : R) * (u⁻¹ : Rˣ)) * (1 - b) := by rw [Units.mul_inv]
        _ = (u : R) * ((u⁻¹ : Rˣ) * (1 - b)) := mul_assoc _ _ _⟩
  rw [← mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ ⟨(u⁻¹ : Rˣ), 0, by simp⟩ hcop1 hdiv,
    ← mennickeChar_symm hN hBass φ hφ (u : R) 1 hcop1]
  exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ (u : R)

/-- Second-slot unit vanishing (`\label{prop:bms-mrc-props}`). -/
theorem mennickeChar_unit_second {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (a : R) (u : Rˣ) :
    mennickeChar (by omega : 2 ≤ N) φ a (u : R) ⟨0, (u⁻¹ : Rˣ), by simp⟩ = 1 := by
  let hcop : IsCoprime a (u : R) := ⟨0, (u⁻¹ : Rˣ), by simp⟩
  rw [← mennickeChar_symm hN hBass φ hφ a (u : R) hcop,
    mennickeChar_congr (by omega : 2 ≤ N) φ hφ hcop.symm ⟨(u⁻¹ : Rˣ), 0, by simp⟩ rfl rfl]
  exact mennickeChar_unit_first hN hBass φ hφ u a

/-! ### 3. Tame Local Residue Characters and `RayClassGroup` Factorization -/

private theorem isCoprime_of_mk_isUnit {R : Type*} [CommRing R] (a b : R)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {a}) b)) : IsCoprime a b := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨c, hc⟩ :=
    Ideal.Quotient.mk_surjective ((v⁻¹ : (R ⧸ Ideal.span {a})ˣ) : R ⧸ Ideal.span {a})
  have hmul : Ideal.Quotient.mk (Ideal.span {a}) (b * c) =
      Ideal.Quotient.mk (Ideal.span {a}) 1 := by
    rw [map_mul, map_one, hc, ← hv, Units.mul_inv]
  have hmem : b * c - 1 ∈ Ideal.span {a} := Ideal.Quotient.eq.mp hmul
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨-r, c, by linear_combination hr⟩

private theorem exists_add_eq_one_of_isCoprime {R : Type*} [CommRing R] {I J : Ideal R}
    (hcop : IsCoprime I J) : ∃ x ∈ I, ∃ y ∈ J, x + y = 1 := by
  have hsup : I ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have h1 : (1 : R) ∈ I ⊔ J := hsup ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  exact ⟨x, hx, y, hy, hxy⟩

private theorem isCoprime_of_isMaximal_of_not_le {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : P.IsMaximal) (hnot : ¬ (J ≤ P)) : IsCoprime P J := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra hne_top
  exact hnot (le_sup_right.trans (hP.eq_of_le hne_top le_sup_left).symm.le)

private theorem isCoprime_span_of_mk_isUnit {R : Type*} [CommRing R] {I : Ideal R} {b : R}
    (hu : IsUnit (Ideal.Quotient.mk I b)) : IsCoprime I (Ideal.span {b}) := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((v⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)
  have hmul : Ideal.Quotient.mk I (b * c) = Ideal.Quotient.mk I 1 := by
    rw [map_mul, map_one, hc, ← hv, Units.mul_inv]
  have hmem : 1 - b * c ∈ I := Ideal.Quotient.eq.mp hmul.symm
  refine Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.eq_top_iff_one _).mpr ?_)
  have hid : (1 : R) = (1 - b * c) + b * c := by ring
  rw [hid]
  exact Submodule.add_mem_sup hmem (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)

private theorem isUnit_mk_of_isCoprime_span {R : Type*} [CommRing R] {I : Ideal R} {b : R}
    (hcop : IsCoprime I (Ideal.span {b})) : IsUnit (Ideal.Quotient.mk I b) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_add_eq_one_of_isCoprime hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hmul : Ideal.Quotient.mk I b * Ideal.Quotient.mk I c = 1 := by
    rw [← map_mul]
    have heq : b * c - 1 = -x := by linear_combination hxy
    exact (Ideal.Quotient.eq.mpr (heq ▸ I.neg_mem hx)).trans (map_one _)
  exact (⟨Ideal.Quotient.mk I b, Ideal.Quotient.mk I c, hmul,
    mul_comm (Ideal.Quotient.mk I c) _ ▸ hmul⟩ : (R ⧸ I)ˣ).isUnit

/-- Quotient-unit homomorphism `(R ⧸ Ideal.span {a})ˣ →* M` induced by `mennickeChar φ a ·`
(`\label{def:bms-mrc-local}`). -/
def mennickeQuotHom {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (a : R) :
    (R ⧸ Ideal.span {a})ˣ →* M where
  toFun u :=
    let b := (Ideal.Quotient.mk_surjective (u : R ⧸ Ideal.span {a})).choose
    have hb : Ideal.Quotient.mk (Ideal.span {a}) b = u :=
      (Ideal.Quotient.mk_surjective (u : R ⧸ Ideal.span {a})).choose_spec
    mennickeChar (by omega : 2 ≤ N) φ a b (isCoprime_of_mk_isUnit a b (hb ▸ u.isUnit))
  map_one' := by
    let b := (Ideal.Quotient.mk_surjective (1 : R ⧸ Ideal.span {a})).choose
    have hb : Ideal.Quotient.mk (Ideal.span {a}) b = 1 :=
      (Ideal.Quotient.mk_surjective (1 : R ⧸ Ideal.span {a})).choose_spec
    have hmem : b - 1 ∈ Ideal.span {a} := Ideal.Quotient.eq.mp (hb.trans (map_one _).symm)
    change mennickeChar (by omega : 2 ≤ N) φ a b _ = 1
    rw [mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ isCoprime_one_right _ hmem,
      ← mennickeChar_symm hN hBass φ hφ a 1 isCoprime_one_right]
    exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ a
  map_mul' u₁ u₂ := by
    let b₁ := (Ideal.Quotient.mk_surjective (u₁ : R ⧸ Ideal.span {a})).choose
    have hb₁ : Ideal.Quotient.mk (Ideal.span {a}) b₁ = u₁ :=
      (Ideal.Quotient.mk_surjective (u₁ : R ⧸ Ideal.span {a})).choose_spec
    let b₂ := (Ideal.Quotient.mk_surjective (u₂ : R ⧸ Ideal.span {a})).choose
    have hb₂ : Ideal.Quotient.mk (Ideal.span {a}) b₂ = u₂ :=
      (Ideal.Quotient.mk_surjective (u₂ : R ⧸ Ideal.span {a})).choose_spec
    let b₁₂ := (Ideal.Quotient.mk_surjective ((u₁ * u₂ : (R ⧸ Ideal.span {a})ˣ) :
      R ⧸ Ideal.span {a})).choose
    have hb₁₂ : Ideal.Quotient.mk (Ideal.span {a}) b₁₂ = (u₁ : R ⧸ Ideal.span {a}) * u₂ :=
      (Ideal.Quotient.mk_surjective ((u₁ * u₂ : (R ⧸ Ideal.span {a})ˣ) :
        R ⧸ Ideal.span {a})).choose_spec
    have hmem : b₁₂ - b₁ * b₂ ∈ Ideal.span {a} := by
      apply Ideal.Quotient.eq.mp
      rw [hb₁₂, map_mul, hb₁, hb₂]
    have hc1 := isCoprime_of_mk_isUnit a b₁ (hb₁ ▸ u₁.isUnit)
    have hc2 := isCoprime_of_mk_isUnit a b₂ (hb₂ ▸ u₂.isUnit)
    change mennickeChar (by omega : 2 ≤ N) φ a b₁₂ _ =
      mennickeChar (by omega : 2 ≤ N) φ a b₁ hc1 * mennickeChar (by omega : 2 ≤ N) φ a b₂ hc2
    rw [mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ (hc1.mul_right hc2) _ hmem]
    exact mennickeChar_mul_second hN hBass φ hφ a b₁ b₂ hc1 hc2

private theorem mennickeQuotHom_mk {N : ℕ} (hN : 4 ≤ N) {R M : Type*} [CommRing R] [CommGroup M]
    (hBass : HasBassStab R) (φ : Matrix.SpecialLinearGroup (Fin N) R →* M)
    (hφ : ∀ g ∈ elemSubgroup N R, φ g = 1) (a b : R) (hcop : IsCoprime a b)
    (u : (R ⧸ Ideal.span {a})ˣ) (hu : (u : R ⧸ Ideal.span {a}) = Ideal.Quotient.mk _ b) :
    mennickeQuotHom hN hBass φ hφ a u = mennickeChar (by omega : 2 ≤ N) φ a b hcop := by
  let b₀ := (Ideal.Quotient.mk_surjective (u : R ⧸ Ideal.span {a})).choose
  have hb₀ : Ideal.Quotient.mk (Ideal.span {a}) b₀ = u :=
    (Ideal.Quotient.mk_surjective (u : R ⧸ Ideal.span {a})).choose_spec
  have hmem : b₀ - b ∈ Ideal.span {a} := Ideal.Quotient.eq.mp (hb₀.trans hu)
  let hc₀ := isCoprime_of_mk_isUnit a b₀ (hb₀ ▸ u.isUnit)
  exact mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ hcop hc₀ hmem

private theorem exists_uniformizer_elem {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : 𝓞 K, π ∈ v.asIdeal ∧ π ∉ v.asIdeal ^ 2 ∧ π ≠ 0 ∧
      ∃ J : Ideal (𝓞 K), Ideal.span {π} = v.asIdeal * J ∧ ¬ (J ≤ v.asIdeal) ∧
        IsCoprime v.asIdeal J := by
  have hlt : v.asIdeal ^ 2 < v.asIdeal := by
    let _ := v.isPrime
    have h1 := Ideal.pow_succ_lt_pow v.ne_bot 1
    simpa only [pow_one] using h1
  obtain ⟨π, hπ_mem, hπ_not⟩ := IsConcreteLE.exists_of_lt hlt
  have hπ_ne : π ≠ 0 := fun h0 ↦ hπ_not (h0 ▸ (v.asIdeal ^ 2).zero_mem)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hπ_mem)
  have hnot_le : ¬ (J ≤ v.asIdeal) := fun hle ↦ by
    have hmul : v.asIdeal * J ≤ v.asIdeal ^ 2 := by
      rw [sq]
      exact Ideal.mul_mono_right hle
    exact hπ_not (hmul (hJ ▸ Ideal.subset_span (Set.mem_singleton π)))
  exact ⟨π, hπ_mem, hπ_not, hπ_ne, J, hJ, hnot_le,
    isCoprime_of_isMaximal_of_not_le v.isMaximal hnot_le⟩

private def mkUnitOfCoprime {R : Type*} [CommRing R] {I : Ideal R} {b : R}
    (hcop : IsCoprime I (Ideal.span {b})) : (R ⧸ I)ˣ :=
  IsUnit.unit (isUnit_mk_of_isCoprime_span hcop)

private theorem coe_mkUnitOfCoprime {R : Type*} [CommRing R] {I : Ideal R} {b : R}
    (hcop : IsCoprime I (Ideal.span {b})) :
    ((mkUnitOfCoprime hcop : (R ⧸ I)ˣ) : R ⧸ I) = Ideal.Quotient.mk I b :=
  IsUnit.unit_spec (isUnit_mk_of_isCoprime_span hcop)

/-- **Local Tame Mennicke Character `localMennickeChar`** at `v : HeightOneSpectrum (𝓞 K)`:
homomorphism `(𝓞 K ⧸ v.asIdeal)ˣ →* M` extracted via CRT splitting at a local uniformizer
`π_v ∈ v.asIdeal \ v.asIdeal ^ 2` (`\label{def:bms-mrc-local}`). -/
def localMennickeChar {K : Type*} [Field K] [NumberField K] {N : ℕ} (hN : 4 ≤ N)
    {M : Type*} [CommGroup M] (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1) (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal)ˣ →* M :=
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let π := (exists_uniformizer_elem v).choose
  let J := (exists_uniformizer_elem v).choose_spec.2.2.2.choose
  have hspan : Ideal.span {π} = v.asIdeal * J :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.1
  have hcop : IsCoprime v.asIdeal J :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.2.2
  let hex := exists_add_eq_one_of_isCoprime hcop
  let x := hex.choose
  let y := hex.choose_spec.2.choose
  have hx_mem : x ∈ v.asIdeal := hex.choose_spec.1
  have hy_mem : y ∈ J := hex.choose_spec.2.choose_spec.1
  have hxy : x + y = 1 := hex.choose_spec.2.choose_spec.2
  let crtEmb : (𝓞 K ⧸ v.asIdeal)ˣ →* (𝓞 K ⧸ Ideal.span {π})ˣ :=
    { toFun := fun u ↦
        let b₀ := (Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ v.asIdeal)).choose
        have hb₀ : Ideal.Quotient.mk v.asIdeal b₀ = u :=
          (Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ v.asIdeal)).choose_spec
        let b := 1 + y * (b₀ - 1)
        have hb_v : Ideal.Quotient.mk v.asIdeal b = u := by
          have hy1 : Ideal.Quotient.mk v.asIdeal y = 1 := by
            have hmk := congrArg (Ideal.Quotient.mk v.asIdeal) hxy
            rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem, zero_add] at hmk
            exact hmk
          dsimp only [b]
          rw [map_add, map_one, map_mul, map_sub, map_one, hy1, one_mul, hb₀, add_sub_cancel]
        have hb_J : Ideal.Quotient.mk J b = 1 := by
          dsimp only [b]
          rw [map_add, map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hy_mem, zero_mul,
            add_zero]
        have hcop_b : IsCoprime (Ideal.span {π}) (Ideal.span {b}) := by
          rw [hspan]
          refine IsCoprime.mul_left
            (isCoprime_span_of_mk_isUnit (hb_v ▸ u.isUnit))
            (isCoprime_span_of_mk_isUnit (hb_J ▸ isUnit_one))
        mkUnitOfCoprime hcop_b
      map_one' := by
        apply Units.ext
        change Units.val (mkUnitOfCoprime _) = 1
        rw [coe_mkUnitOfCoprime, ← map_one (Ideal.Quotient.mk (Ideal.span {π})),
          Ideal.Quotient.eq, hspan, Ideal.mul_eq_inf_of_isCoprime hcop, Submodule.mem_inf]
        let b₀ := (Ideal.Quotient.mk_surjective (1 : 𝓞 K ⧸ v.asIdeal)).choose
        have hb₀ : Ideal.Quotient.mk v.asIdeal b₀ = 1 :=
          (Ideal.Quotient.mk_surjective (1 : 𝓞 K ⧸ v.asIdeal)).choose_spec
        have hb₀_mem : b₀ - 1 ∈ v.asIdeal :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hb₀, map_one, sub_self])
        refine ⟨?_, ?_⟩
        · simpa only [add_sub_cancel_left] using v.asIdeal.mul_mem_left _ hb₀_mem
        · simpa only [add_sub_cancel_left] using J.mul_mem_right _ hy_mem
      map_mul' := fun u₁ u₂ ↦ by
        apply Units.ext
        change Units.val (mkUnitOfCoprime _) =
          Units.val (mkUnitOfCoprime _) * Units.val (mkUnitOfCoprime _)
        rw [coe_mkUnitOfCoprime, coe_mkUnitOfCoprime, coe_mkUnitOfCoprime,
          ← map_mul, Ideal.Quotient.eq, hspan, Ideal.mul_eq_inf_of_isCoprime hcop,
          Submodule.mem_inf]
        let b₁ := (Ideal.Quotient.mk_surjective (u₁ : 𝓞 K ⧸ v.asIdeal)).choose
        have hb₁ : Ideal.Quotient.mk v.asIdeal b₁ = u₁ :=
          (Ideal.Quotient.mk_surjective (u₁ : 𝓞 K ⧸ v.asIdeal)).choose_spec
        let b₂ := (Ideal.Quotient.mk_surjective (u₂ : 𝓞 K ⧸ v.asIdeal)).choose
        have hb₂ : Ideal.Quotient.mk v.asIdeal b₂ = u₂ :=
          (Ideal.Quotient.mk_surjective (u₂ : 𝓞 K ⧸ v.asIdeal)).choose_spec
        let b₁₂ := (Ideal.Quotient.mk_surjective
          ((u₁ * u₂ : (𝓞 K ⧸ v.asIdeal)ˣ) : 𝓞 K ⧸ v.asIdeal)).choose
        have hb₁₂ : Ideal.Quotient.mk v.asIdeal b₁₂ = (u₁ : 𝓞 K ⧸ v.asIdeal) * u₂ :=
          (Ideal.Quotient.mk_surjective
            ((u₁ * u₂ : (𝓞 K ⧸ v.asIdeal)ˣ) : 𝓞 K ⧸ v.asIdeal)).choose_spec
        refine ⟨?_, ?_⟩
        · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
          have hy1 : Ideal.Quotient.mk v.asIdeal y = 1 := by
            have hmk := congrArg (Ideal.Quotient.mk v.asIdeal) hxy
            rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem, zero_add] at hmk
            exact hmk
          simp only [map_add, map_one, map_mul, map_sub, hy1, one_mul, add_sub_cancel]
          rw [hb₁₂, hb₁, hb₂, sub_self]
        · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
          have hy0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy_mem
          simp [hy0] }
  (mennickeQuotHom hN hBass φ hφ π).comp crtEmb

/-- Unit residue `b mod v` for `b ∉ v.asIdeal` (`\label{def:bms-mrc-local}`). -/
def residueUnitAt {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (b : 𝓞 K) (hb : b ∉ v.asIdeal) : (𝓞 K ⧸ v.asIdeal)ˣ :=
  let _ := Ideal.Quotient.field v.asIdeal
  IsUnit.unit (Ne.isUnit (fun h0 ↦ hb (Ideal.Quotient.eq_zero_iff_mem.mp h0)))

/-- Underlying residue class of `residueUnitAt v b hb` (`\label{def:bms-mrc-local}`). -/
@[simp]
theorem coe_residueUnitAt {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (b : 𝓞 K) (hb : b ∉ v.asIdeal) :
    ((residueUnitAt v b hb : (𝓞 K ⧸ v.asIdeal)ˣ) : 𝓞 K ⧸ v.asIdeal) =
      Ideal.Quotient.mk v.asIdeal b := by
  let _ := Ideal.Quotient.field v.asIdeal
  exact IsUnit.unit_spec (Ne.isUnit (fun h0 ↦ hb (Ideal.Quotient.eq_zero_iff_mem.mp h0)))

/-- Evaluation of `localMennickeChar` on any `b : 𝓞 K` congruent to `1` modulo the cofactor `J_v`:
if `b ∉ v.asIdeal`, `localMennickeChar` agrees with `mennickeChar` at `π_v` when `b - 1 ∈ J_v`
(`\label{thm:bms-mrc-decomp}`). -/
private theorem localMennickeChar_eq_of_sub_one_mem {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1) (v : HeightOneSpectrum (𝓞 K))
    (b : 𝓞 K) (hb_not : b ∉ v.asIdeal)
    (hb_J : b - 1 ∈ (exists_uniformizer_elem v).choose_spec.2.2.2.choose)
    (hcop_π : IsCoprime (exists_uniformizer_elem v).choose b) :
    localMennickeChar hN φ hφ v (residueUnitAt v b hb_not) =
      mennickeChar (by omega : 2 ≤ N) φ (exists_uniformizer_elem v).choose b hcop_π := by
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let u : (𝓞 K ⧸ v.asIdeal)ˣ := residueUnitAt v b hb_not
  have hu_val : (u : 𝓞 K ⧸ v.asIdeal) = Ideal.Quotient.mk v.asIdeal b :=
    coe_residueUnitAt v b hb_not
  let π := (exists_uniformizer_elem v).choose
  let J := (exists_uniformizer_elem v).choose_spec.2.2.2.choose
  have hspan : Ideal.span {π} = v.asIdeal * J :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.1
  have hcop : IsCoprime v.asIdeal J :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.2.2
  let hex := exists_add_eq_one_of_isCoprime hcop
  let x := hex.choose
  let y := hex.choose_spec.2.choose
  have hx_mem : x ∈ v.asIdeal := hex.choose_spec.1
  have hy_J : y ∈ J := hex.choose_spec.2.choose_spec.1
  have hxy : x + y = 1 := hex.choose_spec.2.choose_spec.2
  let b₀ := (Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ v.asIdeal)).choose
  have hb₀ : Ideal.Quotient.mk v.asIdeal b₀ = u :=
    (Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ v.asIdeal)).choose_spec
  let b_crt : 𝓞 K := 1 + y * (b₀ - 1)
  have hdiff_π : b_crt - b ∈ Ideal.span {π} := by
    rw [hspan, Ideal.mul_eq_inf_of_isCoprime hcop, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hy1 : Ideal.Quotient.mk v.asIdeal y = 1 := by
        have hmk := congrArg (Ideal.Quotient.mk v.asIdeal) hxy
        rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem, zero_add] at hmk
        exact hmk
      dsimp only [b_crt]
      rw [map_add, map_one, map_mul, map_sub, map_one, hy1, one_mul, hb₀, hu_val,
        add_sub_cancel, sub_self]
    · have hy_mem : y * (b₀ - 1) ∈ J := J.mul_mem_right _ hy_J
      have heq_sub : b_crt - b = y * (b₀ - 1) - (b - 1) := by
        dsimp only [b_crt]
        ring
      rw [heq_sub]
      exact J.sub_mem hy_mem hb_J
  have hcop_crt : IsCoprime π b_crt := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hdiff_π
    obtain ⟨r₁, r₂, hr⟩ := hcop_π
    exact ⟨r₁ - r₂ * s, r₂, by linear_combination hr + r₂ * hs⟩
  change mennickeQuotHom hN hBass φ hφ π
    (mkUnitOfCoprime ((Ideal.isCoprime_span_singleton_iff π b_crt).mpr hcop_crt)) =
    mennickeChar (by omega : 2 ≤ N) φ π b hcop_π
  rw [mennickeQuotHom_mk hN hBass φ hφ π b_crt hcop_crt _ (coe_mkUnitOfCoprime _)]
  exact mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ hcop_π hcop_crt hdiff_π

/-- **Vanishing Above `p`**: if `(p : 𝓞 K) ∈ v.asIdeal` (`p` prime) and `M` has exponent dividing
`p` (`∀ m : M, m ^ p = 1`), then `localMennickeChar` at `v` is identically `1`
(`\label{thm:bms-mrc-decomp}`). -/
theorem localMennickeChar_eq_one_of_natCast_mem {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {p : ℕ} (hp : p.Prime) {M : Type*} [CommGroup M]
    (hM : ∀ m : M, m ^ p = 1)
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    (v : HeightOneSpectrum (𝓞 K)) (hpv : (p : 𝓞 K) ∈ v.asIdeal)
    (u : (𝓞 K ⧸ v.asIdeal)ˣ) :
    localMennickeChar hN φ hφ v u = 1 := by
  classical
  let _ := Ideal.Quotient.field v.asIdeal
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hchar : CharP (𝓞 K ⧸ v.asIdeal) p := by
    refine ⟨fun n ↦ ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hn
      by_contra hndvd
      have hcop_np : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop_np
      have hp_int : ((p : ℤ) : 𝓞 K) ∈ v.asIdeal := by simpa using hpv
      have hn_int : ((n : ℤ) : 𝓞 K) ∈ v.asIdeal := by simpa using hn
      have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
        have hlin : (a : 𝓞 K) * ((p : ℤ) : 𝓞 K) + (b : 𝓞 K) * ((n : ℤ) : 𝓞 K) = 1 := by
          exact_mod_cast hab
        rw [← hlin]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hp_int)
          (v.asIdeal.mul_mem_left _ hn_int)
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul]
      exact v.asIdeal.mul_mem_right _ hpv
  obtain ⟨f, _, hcard⟩ := FiniteField.card (K := 𝓞 K ⧸ v.asIdeal) p
  have hcard_u : Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ = p ^ (f : ℕ) - 1 := by
    rw [Fintype.card_units, hcard]
  have hcop_card : Nat.Coprime (Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ) p := by
    rw [hcard_u, Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hpow_dvd : p ∣ p ^ (f : ℕ) := dvd_pow_self p f.pos.ne'
    have h1_le : 1 ≤ p ^ (f : ℕ) := Nat.one_le_pow (f : ℕ) p hp.pos
    have hdvd1 : p ∣ p ^ (f : ℕ) - (p ^ (f : ℕ) - 1) := Nat.dvd_sub hpow_dvd hdvd
    rw [Nat.sub_sub_self h1_le] at hdvd1
    exact hp.not_dvd_one hdvd1
  obtain ⟨r, s, hrs⟩ := Nat.isCoprime_iff_coprime.mpr hcop_card
  let z := localMennickeChar hN φ hφ v u
  have hz_card : z ^ Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ = 1 := by
    dsimp only [z]
    rw [← map_pow, pow_card_eq_one, map_one]
  have hz_p : z ^ p = 1 := hM z
  calc z = z ^ (1 : ℤ) := (zpow_one z).symm
    _ = z ^ (r * (Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ : ℤ) + s * (p : ℤ)) := by rw [hrs]
    _ = (z ^ (Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ : ℤ)) ^ r * (z ^ (p : ℤ)) ^ s := by
        rw [_root_.zpow_add, mul_comm r, mul_comm s, _root_.zpow_mul, _root_.zpow_mul]
    _ = 1 := by simp [zpow_natCast, hz_card, hz_p]

/-- Multiplicative homomorphism `integralIdealsPrimeTo 𝔪_b →* M` multiplying `localMennickeChar`
across `normalizedFactors` (`\label{def:bms-mrc-local}`). -/
def mennickeIdealHom {K : Type*} [Field K] [NumberField K] {N : ℕ} (hN : 4 ≤ N)
    {M : Type*} [CommGroup M] (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1) {b : 𝓞 K} (hb0 : b ≠ 0) :
    let 𝔪 : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
    integralIdealsPrimeTo 𝔪 →* M := by
  classical
  let 𝔪 : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
  let termAt (P : Ideal (𝓞 K)) : M :=
    if h : P.IsMaximal ∧ b ∉ P then
      let hne : P ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField h.1 (NumberField.RingOfIntegers.not_isField K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨P, h.1.isPrime, hne⟩
      localMennickeChar hN φ hφ v (residueUnitAt v b h.2)
    else 1
  exact
    { toFun := fun J ↦ ((normalizedFactors (J : Ideal (𝓞 K))).map termAt).prod
      map_one' := by
        change ((normalizedFactors (1 : Ideal (𝓞 K))).map termAt).prod = 1
        rw [normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
      map_mul' := fun J₁ J₂ ↦ by
        have h1 : (J₁ : Ideal (𝓞 K)) ≠ ⊥ :=
          (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J₁.2)).1
        have h2 : (J₂ : Ideal (𝓞 K)) ≠ ⊥ :=
          (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J₂.2)).1
        change ((normalizedFactors ((J₁ : Ideal (𝓞 K)) * (J₂ : Ideal (𝓞 K)))).map termAt).prod = _
        rw [normalizedFactors_mul h1 h2, Multiset.map_add, Multiset.prod_add] }

private theorem single_prime_pow_mennicke {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {a b : 𝓞 K} (v : HeightOneSpectrum (𝓞 K)) {e : ℕ} (he : 1 ≤ e)
    {Q_P : Ideal (𝓞 K)} (hspan_a : Ideal.span {a} = v.asIdeal ^ e * Q_P)
    (hnot_le : ¬ (Q_P ≤ v.asIdeal)) (hb_not : b ∉ v.asIdeal) (hb_Q : b - 1 ∈ Q_P)
    (hcop_ab : IsCoprime a b) :
    mennickeChar (by omega : 2 ≤ N) φ a b hcop_ab =
      (localMennickeChar hN φ hφ v (residueUnitAt v b hb_not)) ^ e := by
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let π := (exists_uniformizer_elem v).choose
  let J := (exists_uniformizer_elem v).choose_spec.2.2.2.choose
  have hπ_ne : π ≠ 0 := (exists_uniformizer_elem v).choose_spec.2.2.1
  have hspan_π : Ideal.span {π} = v.asIdeal * J :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.1
  have hnot_J : ¬ (J ≤ v.asIdeal) :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.2.1
  have hcop_vJ : IsCoprime v.asIdeal J :=
    (exists_uniformizer_elem v).choose_spec.2.2.2.choose_spec.2.2
  have hJ_ne_bot : J ^ e ≠ ⊥ := by
    refine pow_ne_zero e fun hJ0 ↦ hπ_ne ?_
    rw [hJ0, mul_zero] at hspan_π
    exact Ideal.span_singleton_eq_bot.mp hspan_π
  let 𝔪_v : Modulus K := ⟨v.asIdeal, v.ne_bot, ∅⟩
  have hJe_cop : J ^ e ∈ integralIdealsPrimeTo 𝔪_v := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    exact ⟨hJ_ne_bot, Ideal.isCoprime_iff_sup_eq.mp (hcop_vJ.symm.pow_left)⟩
  obtain ⟨K₂, d₂, x₂, hxd₂, hx₂_cong, hd₂_span⟩ :=
    exists_isCongrOne_span_eq_mul (𝔪 := 𝔪_v) ⟨J ^ e, hJe_cop⟩
  have hd₂_sub : d₂ - 1 ∈ v.asIdeal := sub_one_mem_of_isCongrOne hxd₂ hx₂_cong
  have hd₂_not : d₂ ∉ v.asIdeal := fun hmem ↦
    v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr
      (by simpa only [sub_sub_cancel] using v.asIdeal.sub_mem hmem hd₂_sub))
  have hd₂_ne : d₂ ≠ 0 := fun h0 ↦ hd₂_not (h0 ▸ v.asIdeal.zero_mem)
  have hK₂_not : ¬ ((K₂ : Ideal (𝓞 K)) ≤ v.asIdeal) := fun hle ↦ by
    have hd_mem : d₂ ∈ v.asIdeal := by
      have hsub : Ideal.span {d₂} ≤ v.asIdeal := by
        rw [hd₂_span]
        exact Ideal.mul_le_right.trans hle
      exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mp hsub
    exact hd₂_not hd_mem
  have hspan_πe : Ideal.span {π ^ e} = v.asIdeal ^ e * J ^ e := by
    rw [← Ideal.span_singleton_pow, hspan_π, mul_pow]
  have hspan_ad₂ : Ideal.span {a * d₂} = Ideal.span {π ^ e} * (Q_P * (K₂ : Ideal (𝓞 K))) := by
    calc Ideal.span {a * d₂}
        = Ideal.span {a} * Ideal.span {d₂} := (Ideal.span_singleton_mul_span_singleton a d₂).symm
      _ = (v.asIdeal ^ e * Q_P) * (J ^ e * (K₂ : Ideal (𝓞 K))) := by rw [hspan_a, hd₂_span]
      _ = (v.asIdeal ^ e * J ^ e) * (Q_P * (K₂ : Ideal (𝓞 K))) := by ring
      _ = Ideal.span {π ^ e} * (Q_P * (K₂ : Ideal (𝓞 K))) := by rw [hspan_πe]
  have had₂_mem : a * d₂ ∈ Ideal.span {π ^ e} := by
    have hle : Ideal.span {a * d₂} ≤ Ideal.span {π ^ e} := by
      rw [hspan_ad₂]
      exact Ideal.mul_le_left
    exact (Ideal.span_singleton_le_iff_mem _).mp hle
  obtain ⟨c₁, hc₁_eq⟩ := Ideal.mem_span_singleton.mp had₂_mem
  have hc₁_span : Ideal.span {c₁} = Q_P * (K₂ : Ideal (𝓞 K)) := by
    have hmul_eq : Ideal.span {π ^ e} * Ideal.span {c₁} =
        Ideal.span {π ^ e} * (Q_P * (K₂ : Ideal (𝓞 K))) := by
      rw [Ideal.span_singleton_mul_span_singleton, ← hc₁_eq, hspan_ad₂]
    exact (Ideal.span_singleton_mul_right_inj (pow_ne_zero e hπ_ne)).mp hmul_eq
  have hc₁_not : c₁ ∉ v.asIdeal := fun hc_mem ↦ by
    have hle : Q_P * (K₂ : Ideal (𝓞 K)) ≤ v.asIdeal := by
      rw [← hc₁_span]
      exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hc_mem
    rcases v.isPrime.mul_le.mp hle with hQ | hK
    · exact hnot_le hQ
    · exact hK₂_not hK
  let Rest : Ideal (𝓞 K) := Q_P * J * Ideal.span {c₁} * Ideal.span {d₂}
  have hcop_Q : IsCoprime v.asIdeal Q_P :=
    isCoprime_of_isMaximal_of_not_le v.isMaximal hnot_le
  have hcop_c₁ : IsCoprime v.asIdeal (Ideal.span {c₁}) :=
    isCoprime_of_isMaximal_of_not_le v.isMaximal
      (fun hle ↦ hc₁_not ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp hle))
  have hcop_d₂ : IsCoprime v.asIdeal (Ideal.span {d₂}) :=
    isCoprime_of_isMaximal_of_not_le v.isMaximal
      (fun hle ↦ hd₂_not ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp hle))
  have hcop_Rest : IsCoprime (v.asIdeal ^ e) Rest :=
    ((hcop_Q.mul_right hcop_vJ).mul_right hcop_c₁).mul_right hcop_d₂ |>.pow_left
  obtain ⟨x, hx_ve, y, hy_Rest, hxy⟩ := exists_add_eq_one_of_isCoprime hcop_Rest
  let b' : 𝓞 K := 1 + y * (b - 1)
  have hb'_sub_b : b' - b ∈ v.asIdeal ^ e := by
    have heq : b' - b = -x * (b - 1) := by
      dsimp only [b']
      linear_combination (b - 1) * hxy
    rw [heq]
    exact (v.asIdeal ^ e).mul_mem_right _ ((v.asIdeal ^ e).neg_mem hx_ve)
  have hy_Q : y ∈ Q_P := by
    have hle : Rest ≤ Q_P :=
      Ideal.mul_le_left.trans (Ideal.mul_le_left.trans Ideal.mul_le_left)
    exact hle hy_Rest
  have hy_J : y ∈ J := by
    have hle : Rest ≤ J :=
      Ideal.mul_le_left.trans (Ideal.mul_le_left.trans Ideal.mul_le_right)
    exact hle hy_Rest
  have hy_c₁ : y ∈ Ideal.span {c₁} := by
    have hle : Rest ≤ Ideal.span {c₁} := Ideal.mul_le_left.trans Ideal.mul_le_right
    exact hle hy_Rest
  have hy_d₂ : y ∈ Ideal.span {d₂} := Ideal.mul_le_right hy_Rest
  have hb'_Q : b' - 1 ∈ Q_P := by
    simpa only [b', add_sub_cancel_left] using Q_P.mul_mem_right (b - 1) hy_Q
  have hb'_J : b' - 1 ∈ J := by
    simpa only [b', add_sub_cancel_left] using J.mul_mem_right (b - 1) hy_J
  have hb'_c₁ : b' - 1 ∈ Ideal.span {c₁} := by
    simpa only [b', add_sub_cancel_left] using (Ideal.span {c₁}).mul_mem_right (b - 1) hy_c₁
  have hb'_d₂ : b' - 1 ∈ Ideal.span {d₂} := by
    simpa only [b', add_sub_cancel_left] using (Ideal.span {d₂}).mul_mem_right (b - 1) hy_d₂
  have hb'_sub_a : b' - b ∈ Ideal.span {a} := by
    rw [hspan_a, Ideal.mul_eq_inf_of_isCoprime hcop_Q.pow_left, Submodule.mem_inf]
    refine ⟨hb'_sub_b, ?_⟩
    have heq : b' - b = (b' - 1) - (b - 1) := by ring
    rw [heq]
    exact Q_P.sub_mem hb'_Q hb_Q
  have hcop_ab' : IsCoprime a b' := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb'_sub_a
    obtain ⟨r₁, r₂, hr⟩ := hcop_ab
    exact ⟨r₁ - r₂ * s, r₂, by linear_combination hr + r₂ * hs⟩
  have hcop_d₂b' : IsCoprime d₂ b' := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb'_d₂
    exact ⟨-s, 1, by linear_combination hs⟩
  have hcop_c₁b' : IsCoprime c₁ b' := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb'_c₁
    exact ⟨-s, 1, by linear_combination hs⟩
  have hb'_not_v : b' ∉ v.asIdeal := fun hmem ↦ by
    have hve_le : v.asIdeal ^ e ≤ v.asIdeal := Ideal.pow_le_self (by omega : e ≠ 0)
    exact hb_not (by simpa only [sub_sub_cancel] using v.asIdeal.sub_mem hmem (hve_le hb'_sub_b))
  have hcop_πb' : IsCoprime π b' := by
    rw [← Ideal.isCoprime_span_singleton_iff π b', hspan_π]
    refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_of_isMaximal_of_not_le v.isMaximal
        (fun hle ↦ hb'_not_v ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp hle))
    · refine Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.eq_top_iff_one _).mpr ?_)
      have hmem1 : (1 : 𝓞 K) = -(b' - 1) + b' := by ring
      rw [hmem1]
      exact Submodule.add_mem_sup (J.neg_mem hb'_J) (Ideal.subset_span (Set.mem_singleton b'))
  have hd₂_one : mennickeChar (by omega : 2 ≤ N) φ d₂ b' hcop_d₂b' = 1 := by
    rw [mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ isCoprime_one_right hcop_d₂b' hb'_d₂,
      ← mennickeChar_symm hN hBass φ hφ d₂ 1 isCoprime_one_right]
    exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ d₂
  have hc₁_one : mennickeChar (by omega : 2 ≤ N) φ c₁ b' hcop_c₁b' = 1 := by
    rw [mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ isCoprime_one_right hcop_c₁b' hb'_c₁,
      ← mennickeChar_symm hN hBass φ hφ c₁ 1 isCoprime_one_right]
    exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ c₁
  have hpow_π : ∀ k : ℕ,
      mennickeChar (by omega : 2 ≤ N) φ (π ^ k) b' (hcop_πb'.pow_left) =
        (mennickeChar (by omega : 2 ≤ N) φ π b' hcop_πb') ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [pow_zero]
        exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ b'
    | succ k ih =>
        have hmul := mennickeChar_mul_first hN hBass φ hφ (π ^ k) π b' hcop_πb'.pow_left hcop_πb'
        have hcongr := mennickeChar_congr (by omega : 2 ≤ N) φ hφ
          (hcop_πb'.pow_left (m := k + 1)) (hcop_πb'.pow_left.mul_left hcop_πb') (pow_succ π k) rfl
        rw [hcongr, hmul, ih, pow_succ]
  have hlhs : mennickeChar (by omega : 2 ≤ N) φ (a * d₂) b' (hcop_ab'.mul_left hcop_d₂b') =
      mennickeChar (by omega : 2 ≤ N) φ a b hcop_ab := by
    rw [mennickeChar_mul_first hN hBass φ hφ a d₂ b' hcop_ab' hcop_d₂b', hd₂_one, mul_one,
      mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ hcop_ab hcop_ab' hb'_sub_a]
  have hrhs : mennickeChar (by omega : 2 ≤ N) φ (π ^ e * c₁) b'
      (hcop_πb'.pow_left.mul_left hcop_c₁b') =
      (mennickeChar (by omega : 2 ≤ N) φ π b' hcop_πb') ^ e := by
    rw [mennickeChar_mul_first hN hBass φ hφ (π ^ e) c₁ b' hcop_πb'.pow_left hcop_c₁b',
      hc₁_one, mul_one, hpow_π e]
  have hbridge : mennickeChar (by omega : 2 ≤ N) φ a b hcop_ab =
      (mennickeChar (by omega : 2 ≤ N) φ π b' hcop_πb') ^ e := by
    rw [← hlhs, ← hrhs]
    exact mennickeChar_congr (by omega : 2 ≤ N) φ hφ _ _ hc₁_eq rfl
  have hunit_eq : residueUnitAt v b hb_not = residueUnitAt v b' hb'_not_v := by
    apply Units.ext
    rw [coe_residueUnitAt, coe_residueUnitAt]
    exact (Ideal.Quotient.eq.mpr (Ideal.pow_le_self (by omega : e ≠ 0) hb'_sub_b)).symm
  rw [hbridge, hunit_eq, localMennickeChar_eq_of_sub_one_mem hN φ hφ v b' hb'_not_v hb'_J
    hcop_πb']

/-- **Prime-Factorization Formula for `mennickeChar`**: for any nonzero `a, b : 𝓞 K` with
`IsCoprime a b`, `mennickeChar φ a b` equals `mennickeIdealHom` applied to `Ideal.span {a}`
(`\label{thm:bms-mrc-decomp}`). -/
theorem mennickeChar_eq_mennickeIdealHom {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    {a b : 𝓞 K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hcop : IsCoprime a b) :
    let 𝔪 : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
    have ha_mem : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪 := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      exact ⟨Ideal.span_singleton_eq_bot.not.mpr ha0,
        Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff a b).mpr hcop)⟩
    mennickeChar (by omega : 2 ≤ N) φ a b hcop =
      mennickeIdealHom hN φ hφ hb0 ⟨Ideal.span {a}, ha_mem⟩ := by
  classical
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let Ia := Ideal.span {a}
  have hIa_ne : Ia ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha0
  let S : Finset (Ideal (𝓞 K)) := (normalizedFactors Ia).toFinset
  let eOf (P : Ideal (𝓞 K)) : ℕ := Multiset.count P (normalizedFactors Ia)
  have hS_max : ∀ P ∈ S, P.IsMaximal := fun P hP ↦
    Ideal.isMaximal_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
  have hb_not_P : ∀ P ∈ S, b ∉ P := fun P hP hbP ↦ by
    have haP : a ∈ P := (Ideal.span_singleton_le_iff_mem P).mp
      (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)))
    obtain ⟨u, w, huw⟩ := hcop
    have h1 : (1 : 𝓞 K) ∈ P := huw ▸ P.add_mem (P.mul_mem_left u haP) (P.mul_mem_left w hbP)
    exact (hS_max P hP).ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hIa_prod : Ia = ∏ P ∈ S, P ^ eOf P :=
    (associated_iff_eq.mp (prod_normalizedFactors hIa_ne)).symm.trans
      (Finset.prod_multiset_count (normalizedFactors Ia))
  have hpair_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime (P ^ eOf P) (Q ^ eOf Q) :=
    fun P hP Q hQ hne ↦
      (Ideal.isCoprime_iff_sup_eq.mpr ((hS_max P hP).coprime_of_ne (hS_max Q hQ) hne)).pow
  have hind : ∀ (T : Finset (Ideal (𝓞 K))) (hTS : T ⊆ S) (bT : 𝓞 K)
      (hcopT : IsCoprime a bT)
      (hbT_one : ∀ Q ∈ S \ T, bT - 1 ∈ Q ^ eOf Q),
      mennickeChar (by omega : 2 ≤ N) φ a bT hcopT =
        ∏ P ∈ T, (if h : P.IsMaximal ∧ bT ∉ P then
          let hne : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h.1
            (NumberField.RingOfIntegers.not_isField K)
          let v : HeightOneSpectrum (𝓞 K) := ⟨P, h.1.isPrime, hne⟩
          localMennickeChar hN φ hφ v (residueUnitAt v bT h.2)
        else 1) ^ eOf P := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
        intro _ bT hcopT hbT_one
        rw [Finset.prod_empty]
        have hmem_all : ∀ P ∈ S, bT - 1 ∈ P ^ eOf P := fun P hP ↦
          hbT_one P (Finset.mem_sdiff.mpr ⟨hP, Finset.notMem_empty P⟩)
        have hmem_Ia : bT - 1 ∈ Ia := by
          rw [hIa_prod]
          have hcop_set : Set.Pairwise (S : Set (Ideal (𝓞 K)))
              (fun P Q ↦ IsCoprime (P ^ eOf P) (Q ^ eOf Q)) :=
            fun P hP Q hQ hne ↦ hpair_cop P hP Q hQ hne
          rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop_set, Submodule.mem_iInf]
          intro P
          rw [Submodule.mem_iInf]
          exact fun hP ↦ hmem_all P hP
        rw [mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ isCoprime_one_right hcopT hmem_Ia,
          ← mennickeChar_symm hN hBass φ hφ a 1 isCoprime_one_right]
        exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ a
    | cons P T hPT ih =>
        intro hTS bT hcopT hbT_one
        have hPS : P ∈ S := hTS (Finset.mem_cons_self P T)
        have hTS' : T ⊆ S := (Finset.subset_cons hPT).trans hTS
        have hP_max : P.IsMaximal := hS_max P hPS
        have heP : 1 ≤ eOf P := Nat.succ_le_of_lt (Multiset.count_pos.mpr
          (Multiset.mem_toFinset.mp hPS))
        let Q_P : Ideal (𝓞 K) := ∏ Q ∈ S.erase P, Q ^ eOf Q
        have hspan_P : Ia = P ^ eOf P * Q_P := by
          rw [hIa_prod, ← Finset.mul_prod_erase S _ hPS]
        have hcop_PQ : IsCoprime (P ^ eOf P) Q_P :=
          IsCoprime.prod_right fun Q hQ ↦
            hpair_cop P hPS Q (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ).symm
        obtain ⟨u, hu_P, w, hw_Q, huw⟩ := exists_add_eq_one_of_isCoprime hcop_PQ
        let b₁ : 𝓞 K := 1 + w * (bT - 1)
        let b₂ : 𝓞 K := 1 + u * (bT - 1)
        have hprod_diff : b₁ * b₂ - bT ∈ Ia := by
          have hid : b₁ * b₂ - bT = u * w * (bT - 1) ^ 2 + (u + w - 1) * (bT - 1) := by
            dsimp only [b₁, b₂]
            ring
          rw [hid, huw, sub_self, zero_mul, add_zero, hspan_P]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hu_P hw_Q)
        have hb₁_sub_P : b₁ - bT ∈ P ^ eOf P := by
          have heq : b₁ - bT = -u * (bT - 1) := by
            dsimp only [b₁]
            linear_combination (bT - 1) * huw
          rw [heq]
          exact (P ^ eOf P).mul_mem_right _ ((P ^ eOf P).neg_mem hu_P)
        have hb₁_Q : b₁ - 1 ∈ Q_P := by
          simpa only [b₁, add_sub_cancel_left] using Q_P.mul_mem_right (bT - 1) hw_Q
        have hb₂_P : b₂ - 1 ∈ P ^ eOf P := by
          simpa only [b₂, add_sub_cancel_left] using (P ^ eOf P).mul_mem_right (bT - 1) hu_P
        have hb₂_sub_Q : ∀ Q ∈ T, b₂ - bT ∈ Q ^ eOf Q := fun Q hQT ↦ by
          have hQ_er : Q ∈ S.erase P :=
            Finset.mem_erase.mpr ⟨fun hQP ↦ hPT (hQP ▸ hQT), hTS' hQT⟩
          have hw_Q0 : w ∈ Q ^ eOf Q :=
            (Finset.dvd_prod_of_mem (fun R ↦ R ^ eOf R) hQ_er |> Ideal.le_of_dvd) hw_Q
          have heq : b₂ - bT = -w * (bT - 1) := by
            dsimp only [b₂]
            linear_combination (bT - 1) * huw
          rw [heq]
          exact (Q ^ eOf Q).mul_mem_right _ ((Q ^ eOf Q).neg_mem hw_Q0)
        have hb₂_one : ∀ Q ∈ S \ T, b₂ - 1 ∈ Q ^ eOf Q := fun Q hQs ↦ by
          by_cases hQP : Q = P
          · subst hQP
            exact hb₂_P
          · have hQ_cons : Q ∈ S \ Finset.cons P T hPT :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hQs).1,
                fun hmem ↦ (Finset.mem_cons.mp hmem).elim hQP (Finset.mem_sdiff.mp hQs).2⟩
            simpa only [b₂, add_sub_cancel_left] using
              (Q ^ eOf Q).mul_mem_left u (hbT_one Q hQ_cons)
        have hcop_prod : IsCoprime a (b₁ * b₂) := by
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hprod_diff
          obtain ⟨r₁, r₂, hr⟩ := hcopT
          exact ⟨r₁ - r₂ * s, r₂, by linear_combination hr + r₂ * hs⟩
        have hcop₁ : IsCoprime a b₁ := hcop_prod.of_mul_right_left
        have hcop₂ : IsCoprime a b₂ := hcop_prod.of_mul_right_right
        have hsplit : mennickeChar (by omega : 2 ≤ N) φ a bT hcopT =
            mennickeChar (by omega : 2 ≤ N) φ a b₁ hcop₁ *
              mennickeChar (by omega : 2 ≤ N) φ a b₂ hcop₂ := by
          rw [← mennickeChar_mul_second hN hBass φ hφ a b₁ b₂ hcop₁ hcop₂]
          exact (mennickeChar_congr_second (by omega : 2 ≤ N) φ hφ hcopT hcop_prod hprod_diff).symm
        have hbT_not_P : bT ∉ P := fun hmem ↦ by
          obtain ⟨r₁, r₂, hr⟩ := hcopT
          have haP : a ∈ P := (Ideal.span_singleton_le_iff_mem P).mp
            (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hPS)))
          exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr
            (hr ▸ P.add_mem (P.mul_mem_left _ haP) (P.mul_mem_left _ hmem)))
        have hb₁_not_P : b₁ ∉ P := fun hmem ↦ hbT_not_P <| by
          simpa only [sub_sub_cancel] using
            P.sub_mem hmem (Ideal.pow_le_self (by omega : eOf P ≠ 0) hb₁_sub_P)
        have hP_ne_bot : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP_max
          (NumberField.RingOfIntegers.not_isField K)
        let vP : HeightOneSpectrum (𝓞 K) := ⟨P, hP_max.isPrime, hP_ne_bot⟩
        have hnot_QP : ¬ (Q_P ≤ P) := fun hle ↦
          hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr
            (huw ▸ P.add_mem (Ideal.pow_le_self (by omega : eOf P ≠ 0) hu_P) (hle hw_Q)))
        have hterm₁ := single_prime_pow_mennicke hN φ hφ vP heP hspan_P hnot_QP
          hb₁_not_P hb₁_Q hcop₁
        have hu_eq : residueUnitAt vP b₁ hb₁_not_P = residueUnitAt vP bT hbT_not_P := by
          apply Units.ext
          rw [coe_residueUnitAt, coe_residueUnitAt]
          exact Ideal.Quotient.eq.mpr (Ideal.pow_le_self (by omega : eOf P ≠ 0) hb₁_sub_P)
        rw [hu_eq] at hterm₁
        have hterm₂ := ih hTS' b₂ hcop₂ hb₂_one
        rw [hsplit, hterm₁, hterm₂, Finset.prod_cons, dite_eq_left ⟨hP_max, hbT_not_P⟩]
        refine congrArg (_ * ·) (Finset.prod_congr rfl fun Q hQT ↦ ?_)
        have hQ_max : Q.IsMaximal := hS_max Q (hTS' hQT)
        have heQ : 1 ≤ eOf Q := Nat.succ_le_of_lt (Multiset.count_pos.mpr
          (Multiset.mem_toFinset.mp (hTS' hQT)))
        have hbT_not_Q : bT ∉ Q := fun hmem ↦ by
          obtain ⟨r₁, r₂, hr⟩ := hcopT
          have haQ : a ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mp
            (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hTS' hQT))))
          exact hQ_max.ne_top ((Ideal.eq_top_iff_one Q).mpr
            (hr ▸ Q.add_mem (Q.mul_mem_left _ haQ) (Q.mul_mem_left _ hmem)))
        have hb₂_not_Q : b₂ ∉ Q := fun hmem ↦ hbT_not_Q <| by
          simpa only [sub_sub_cancel] using
            Q.sub_mem hmem (Ideal.pow_le_self (by omega : eOf Q ≠ 0) (hb₂_sub_Q Q hQT))
        rw [dite_eq_left ⟨hQ_max, hb₂_not_Q⟩, dite_eq_left ⟨hQ_max, hbT_not_Q⟩]
        have hQ_ne_bot : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ_max
          (NumberField.RingOfIntegers.not_isField K)
        let vQ : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ_max.isPrime, hQ_ne_bot⟩
        have hvQ_eq : residueUnitAt vQ b₂ hb₂_not_Q = residueUnitAt vQ bT hbT_not_Q := by
          apply Units.ext
          rw [coe_residueUnitAt, coe_residueUnitAt]
          exact Ideal.Quotient.eq.mpr
            (Ideal.pow_le_self (by omega : eOf Q ≠ 0) (hb₂_sub_Q Q hQT))
        exact congrArg (· ^ eOf Q) (congrArg (localMennickeChar hN φ hφ vQ) hvQ_eq)
  have hmain := hind S (Finset.Subset.refl S) b hcop (fun _ h ↦ by simp at h)
  rw [hmain]
  let termAt (P : Ideal (𝓞 K)) : M :=
    if h : P.IsMaximal ∧ b ∉ P then
      let hne : P ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField h.1 (NumberField.RingOfIntegers.not_isField K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨P, h.1.isPrime, hne⟩
      localMennickeChar hN φ hφ v (residueUnitAt v b h.2)
    else 1
  exact (Finset.prod_multiset_map_count (normalizedFactors Ia) termAt).symm

/-- **Ray-Class Factorization `mennickeRayHom`**: for every `b ≠ 0` in `𝓞 K`, `mennickeIdealHom`
descends through `idealClass 𝔪_b` (`𝔪_b = (Ideal.span {b}, ∅)`) to a group homomorphism
`RayClassGroup 𝔪_b →* M` (`\label{thm:bms-mrc-decomp}`). -/
def mennickeRayHom {K : Type*} [Field K] [NumberField K] {N : ℕ} (hN : 4 ≤ N)
    {M : Type*} [CommGroup M] (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1) {b : 𝓞 K} (hb0 : b ≠ 0) :
    RayClassGroup (⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩ : Modulus K) →*
      M := by
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  let 𝔪 : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
  refine idealClassLift (mennickeIdealHom hN φ hφ hb0) fun J hJ1 ↦ ?_
  obtain ⟨α, hα_sub, _, hα_span⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ1
  have hJ_ne_bot : (J : Ideal (𝓞 K)) ≠ ⊥ :=
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)).1
  have hα0 : α ≠ 0 := fun h0 ↦ hJ_ne_bot (by rw [hα_span, h0, Ideal.span_singleton_zero])
  have hcop : IsCoprime α b := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hα_sub
    exact ⟨1, -t, by linear_combination ht⟩
  have hJ_eq : J = ⟨Ideal.span {α}, hα_span ▸ J.2⟩ := Subtype.ext hα_span
  rw [hJ_eq, ← mennickeChar_eq_mennickeIdealHom hN φ hφ hα0 hb0 hcop,
    mennickeChar_congr_first hN hBass φ hφ isCoprime_one_left hcop hα_sub]
  exact mennickeChar_one_first (by omega : 2 ≤ N) φ hφ b

/-- Evaluation of `mennickeRayHom` at the ray class of a maximal ideal `v` prime to `b`
(`\label{thm:bms-mrc-decomp}`). -/
theorem mennickeRayHom_prime {K : Type*} [Field K] [NumberField K] {N : ℕ} (hN : 4 ≤ N)
    {M : Type*} [CommGroup M] (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1) {b : 𝓞 K} (hb0 : b ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (hbv : b ∉ v.asIdeal) :
    let 𝔪 : Modulus K := ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, ∅⟩
    have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      exact ⟨v.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
        (isCoprime_of_isMaximal_of_not_le v.isMaximal
          (fun hle ↦ hbv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp hle)))⟩
    mennickeRayHom hN φ hφ hb0 (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩) =
      localMennickeChar hN φ hφ v (residueUnitAt v b hbv) := by
  classical
  intro 𝔪 hv_mem
  change idealClassLift (mennickeIdealHom hN φ hφ hb0) _ (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩) = _
  rw [idealClassLift_idealClass]
  change ((normalizedFactors v.asIdeal).map _).prod = _
  have hirr := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  rw [normalizedFactors_irreducible hirr, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton, dite_eq_left ⟨v.isMaximal, hbv⟩]

/-- If every `localMennickeChar` at every `v : HeightOneSpectrum (𝓞 K)` is trivial, then `φ = 1`
(`\label{thm:bms-mrc-decomp}`). -/
theorem hom_eq_one_of_forall_localMennickeChar_eq_one {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 4 ≤ N) {M : Type*} [CommGroup M]
    (φ : Matrix.SpecialLinearGroup (Fin N) (𝓞 K) →* M)
    (hφ : ∀ g ∈ elemSubgroup N (𝓞 K), φ g = 1)
    (hloc : ∀ (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K ⧸ v.asIdeal)ˣ),
      localMennickeChar hN φ hφ v u = 1) :
    ∀ g : Matrix.SpecialLinearGroup (Fin N) (𝓞 K), φ g = 1 := by
  classical
  let hBass := DedekindRowReduction.bass_stable_two (𝓞 K)
  obtain ⟨_, hCoset, _⟩ :=
    WhiteheadMennicke.normal_pair_comm_of_hasBassStab (𝓞 K) hBass hN
  intro g
  obtain ⟨A, hAg⟩ := hCoset g
  have hgA : φ g = φ (slPairEmbed (by omega : 2 ≤ N) (𝓞 K) A) := by
    have h1 := hφ _ hAg
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  rw [hgA]
  let a := A.1 0 0
  let b := A.1 0 1
  have hcop : IsCoprime a b := by
    have hd := A.2
    rw [Matrix.det_fin_two] at hd
    refine ⟨A.1 1 1, -A.1 1 0, ?_⟩
    dsimp only [a, b]
    linear_combination hd
  rw [← mennickeChar_eq_of_row (by omega : 2 ≤ N) φ hφ hcop A rfl rfl]
  by_cases ha0 : a = 0
  · obtain ⟨_, w, hw⟩ := id hcop
    rw [ha0, mul_zero, zero_add] at hw
    let uB : (𝓞 K)ˣ := ⟨b, w, mul_comm w b ▸ hw, hw⟩
    exact (mennickeChar_congr (by omega : 2 ≤ N) φ hφ hcop ⟨0, (uB⁻¹ : (𝓞 K)ˣ), by simp [uB, hw]⟩
      rfl rfl).trans (mennickeChar_unit_second hN hBass φ hφ a uB)
  · by_cases hb0 : b = 0
    · obtain ⟨u, _, hu⟩ := id hcop
      rw [hb0, mul_zero, add_zero] at hu
      let uA : (𝓞 K)ˣ := ⟨a, u, mul_comm u a ▸ hu, hu⟩
      exact (mennickeChar_congr (by omega : 2 ≤ N) φ hφ hcop ⟨(uA⁻¹ : (𝓞 K)ˣ), 0, by simp [uA, hu]⟩
        rfl rfl).trans (mennickeChar_unit_first hN hBass φ hφ uA b)
    · rw [mennickeChar_eq_mennickeIdealHom hN φ hφ ha0 hb0 hcop]
      change ((normalizedFactors (Ideal.span {a})).map _).prod = 1
      refine Multiset.prod_eq_one fun m hm ↦ ?_
      obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp hm
      split_ifs with h
      · exact hloc _ _
      · rfl

/-! ### 4. Concrete Ground Producers over `ℚ` -/

/-- Closed `0`-binder ground witness exercising `mennickeChar`, `mennickeQuotHom`,
`localMennickeChar`, `residueUnitAt`, `mennickeIdealHom`, and `mennickeRayHom` over `ℚ`
(`\label{prop:bms-mrc-ground}`). -/
theorem ground_mennicke_ray_char :
    mennickeChar (by omega : 2 ≤ 4)
      (1 : Matrix.SpecialLinearGroup (Fin 4) (𝓞 ℚ) →* Multiplicative (ZMod 2))
      1 0 isCoprime_one_left = 1 ∧
    (∀ u : (𝓞 ℚ ⧸ Ideal.span {(1 : 𝓞 ℚ)})ˣ,
      mennickeQuotHom (by omega : 4 ≤ 4) (DedekindRowReduction.bass_stable_two (𝓞 ℚ))
        (1 : Matrix.SpecialLinearGroup (Fin 4) (𝓞 ℚ) →* Multiplicative (ZMod 2))
        (fun _ _ ↦ rfl) 1 u = 1) ∧
    (∀ (v : HeightOneSpectrum (𝓞 ℚ)),
      localMennickeChar (by omega : 4 ≤ 4)
        (1 : Matrix.SpecialLinearGroup (Fin 4) (𝓞 ℚ) →* Multiplicative (ZMod 2))
        (fun _ _ ↦ rfl) v (residueUnitAt v 1 v.isPrime.one_notMem) = 1) ∧
    mennickeIdealHom (by omega : 4 ≤ 4)
      (1 : Matrix.SpecialLinearGroup (Fin 4) (𝓞 ℚ) →* Multiplicative (ZMod 2))
      (fun _ _ ↦ rfl) (one_ne_zero : (1 : 𝓞 ℚ) ≠ 0) 1 = 1 ∧
    mennickeRayHom (by omega : 4 ≤ 4)
      (1 : Matrix.SpecialLinearGroup (Fin 4) (𝓞 ℚ) →* Multiplicative (ZMod 2))
      (fun _ _ ↦ rfl) (one_ne_zero : (1 : 𝓞 ℚ) ≠ 0) 1 = 1 :=
  ⟨mennickeChar_one_first (by omega : 2 ≤ 4) 1 (fun _ _ ↦ rfl) 0,
   fun u ↦ by
     have hu1 : u = 1 := by
       apply Units.ext
       obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 ℚ ⧸ Ideal.span {(1 : 𝓞 ℚ)})
       rw [← hc, Units.val_one, ← map_one (Ideal.Quotient.mk _)]
       exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c - 1, (one_mul _).symm⟩)
     rw [hu1, map_one],
   fun v ↦ by
     have hu1 : residueUnitAt v 1 v.isPrime.one_notMem = 1 := by
       apply Units.ext
       rw [coe_residueUnitAt, map_one, Units.val_one]
     rw [hu1, map_one],
   map_one _,
   map_one _⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.MennickeRayChar

end
