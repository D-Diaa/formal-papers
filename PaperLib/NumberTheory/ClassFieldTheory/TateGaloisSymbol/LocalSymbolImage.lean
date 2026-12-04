/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import PaperLib.NumberTheory.HilbertSymbol.RealClosed
public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity
public import TauCeti.NumberTheory.ClassFieldTheory.Local.HilbertPairing
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.QuotSMulTop

/-!
# Tate's Local Galois Symbol on $K_2^{\mathrm{M}}/n$: Surjectivity and Real Bijectivity

For a field $K$ containing a primitive $n$-th root of unity $\zeta \in \mu_n(K)$, Tate's local
Galois symbol sends a pure degree-$2$ Milnor symbol $\{a, b\} \in K_2^{\mathrm{M}}(K)$ to the
cup product $(a) \smile_\zeta (b) \in H^2(G_K, \mu_n)$ of the Kummer classes of $a, b \in K^\times$
along the chosen-root pairing $\mu_n \times \mu_n \to \mu_n$. By Tate's Steinberg theorem for cup
products of Kummer classes and universal $n$-torsion of $H^2(G_K, \mu_n)$, this map factors
canonically through an additive homomorphism
$h_{K, n, \zeta} : K_2^{\mathrm{M}}(K) / n K_2^{\mathrm{M}}(K) \to H^2(G_K, \mu_n)$.

This module establishes the local image theory of $h_{K, n, \zeta}$ across nonarchimedean local
fields, real closed fields, and algebraically closed / odd-exponent boundary regimes:

1. **Universal Milnor--Galois cup descent**: pure-symbol generation of $K_2^{\mathrm{M}}(F)$,
   power-divisibility annihilation in $K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$, and the
   descended cyclotomic Milnor--Galois homomorphism `cyclotomicMilnorCupModHom` into
   `continuousCohomology 2 (muNRep n K)`.
2. **Unconditional prime-power surjectivity on nonarchimedean local fields**: for any
   nonarchimedean local field $K$, prime $p$, exponent $n \in \mathbb{N}$, and primitive $p^n$-th
   root of unity $\zeta \in K$, a uniformizer $\varpi \in \mathcal{O}_K$ satisfies
   $\varpi^{p^{n-1}} \notin (K^\times)^{p^n}$ for $n \ge 1$ via the normalized discrete additive
   valuation. Combining Serre's right-nondegeneracy of the local Hilbert pairing with the
   canonical Brauer invariant identification $H^2(G_K, \mu_{p^n}) \simeq_+ \mathbb{Z}/p^n\mathbb{Z}$
   produces a pure symbol generating $\mathbb{Z}/p^n\mathbb{Z}$, proving
   `Function.Surjective (cyclotomicMilnorCupModHom ζ hζ)` for all $n \ge 0$.
3. **Complete mod-$2$ bijectivity on real closed fields and $\mathbb{R}$**: over any ordered real
   closed field $R$, every class in $K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ is either $0$ or
   $[\{-1, -1\}]$, the norm-equation Hilbert symbol satisfies the Steinberg relation, and the
   descended map `realClosedHilbertModEquiv` is an isomorphism
   $K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R) \simeq_+ \mathbb{Z}/2\mathbb{Z}$. Specializing to
   $R = \mathbb{R}$ and comparing with $H^2(G_{\mathbb{R}}, \mu_2) \simeq_+ \mathrm{Br}(\mathbb{R})$
   yields `Function.Bijective (cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two)`.
4. **Concrete $p$-adic / archimedean witnesses and sharpness counterexamples**: unconditional
   instantiations on $\mathbb{Q}_2$, $\mathbb{Q}_q$, and $\mathbb{R}$, contrasted with collapse of
   $K_2^{\mathrm{M}}(\mathbb{C}) / 2 K_2^{\mathrm{M}}(\mathbb{C})$ on algebraically closed fields
   and collapse of $K_2^{\mathrm{M}}(R) / m K_2^{\mathrm{M}}(R)$ for odd $m$ on real closed fields.

## Main declarations

- `PaperLib.TateGaloisSymbol.LocalImage.quotMilnorKTwoMk`: canonical reduction map
  $K_2^{\mathrm{M}}(F) \to_+ K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$.
- `PaperLib.TateGaloisSymbol.LocalImage.cyclotomicMilnorCupHom`: cyclotomic Milnor--Galois cup
  homomorphism $K_2^{\mathrm{M}}(K) \to_+ H^2(G_K, \mu_n)$.
- `PaperLib.TateGaloisSymbol.LocalImage.cyclotomicMilnorCupModHom`: descended homomorphism
  $K_2^{\mathrm{M}}(K) / n K_2^{\mathrm{M}}(K) \to_+ H^2(G_K, \mu_n)$.
- `PaperLib.TateGaloisSymbol.LocalImage.exists_pow_pred_not_mem_powerSubgroup`: existence of a
  uniformizer unit $u \in K^\times$ with $u^{p^{n-1}} \notin (K^\times)^{p^n}$ for $n \ge 1$.
- `PaperLib.TateGaloisSymbol.LocalImage.localMilnorInvariantHom`: composite Brauer-invariant local
  symbol homomorphism $K_2^{\mathrm{M}}(K) / m K_2^{\mathrm{M}}(K) \to_+ \mathbb{Z}/m\mathbb{Z}$.
- `PaperLib.TateGaloisSymbol.LocalImage.cyclotomicMilnorCupModHom_surjective`: unconditional
  surjectivity of $h_{K, p^n, \zeta}$ over any nonarchimedean local field containing $\mu_{p^n}$.
- `PaperLib.TateGaloisSymbol.LocalImage.realClosedHilbertModHom`,
  `PaperLib.TateGaloisSymbol.LocalImage.realClosedHilbertModEquiv`: mod-$2$ Hilbert homomorphism and
  isomorphism $K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R) \simeq_+ \mathbb{Z}/2\mathbb{Z}$ over
  ordered real closed fields.
- `PaperLib.TateGaloisSymbol.LocalImage.realH2MuTwoEquivZMod`,
  `PaperLib.TateGaloisSymbol.LocalImage.cyclotomicMilnorCupModHom_real_bijective`,
  `PaperLib.TateGaloisSymbol.LocalImage.cyclotomicMilnorCupModEquivReal`: bijectivity and canonical
  equivalence $K_2^{\mathrm{M}}(\mathbb{R}) / 2 K_2^{\mathrm{M}}(\mathbb{R}) \simeq_+
  H^2(G_{\mathbb{R}}, \mu_2)$.
- `PaperLib.TateGaloisSymbol.LocalImage.subsingleton_quotSMulTop_milnorK2_realClosed_of_odd`,
  `PaperLib.TateGaloisSymbol.LocalImage.subsingleton_quotSMulTop_two_milnorK2_complex`: sharpness
  counterexamples for odd exponents over real closed fields and mod $2$ over $\mathbb{C}$.
-/

public section

open scoped Pointwise
open ValuativeRel IsNonarchimedeanLocalField TauCeti TauCeti.ClassFieldTheory

namespace PaperLib.TateGaloisSymbol.LocalImage

/-! ### Pure-Symbol Generation of $K_2^{\mathrm{M}}$ and Cyclotomic Milnor--Galois Cup Descent -/

section MilnorDescent

/-- Over any field $F$, two additive homomorphisms out of $K_2^{\mathrm{M}}(F)$ agree whenever they
agree on every pure degree-$2$ Milnor symbol $\{a, b\}$. -/
theorem milnorKTwo_hom_ext {F B : Type*} [Field F] [AddCommGroup B]
    {f g : MilnorKGroup F 2 →+ B}
    (h : ∀ a b : Fˣ, f (milnorSymbolTwo F a b) = g (milnorSymbolTwo F a b)) :
    f = g := by
  let e : B ≃+ Additive (Multiplicative B) := (AddEquiv.additiveMultiplicative B).symm
  have heq : e.toAddMonoidHom.comp f = e.toAddMonoidHom.comp g := by
    apply (milnorKTwoHomEquiv F (Multiplicative B)).injective
    ext a b
    simp only [milnorKTwoHomEquiv_apply, AddMonoidHom.comp_apply]
    rw [h a b]
  ext x
  exact e.injective (DFunLike.congr_fun heq x)

/-- Over any field $F$, the additive group $K_2^{\mathrm{M}}(F)$ is generated by the set of pure
degree-$2$ Milnor symbols $\{a, b\}$ for $a, b \in F^\times$. -/
theorem addSubgroup_closure_milnorSymbolTwo_eq_top (F : Type*) [Field F] :
    AddSubgroup.closure {x : MilnorKGroup F 2 | ∃ a b : Fˣ, x = milnorSymbolTwo F a b} = ⊤ := by
  let S : AddSubgroup (MilnorKGroup F 2) :=
    AddSubgroup.closure {x : MilnorKGroup F 2 | ∃ a b : Fˣ, x = milnorSymbolTwo F a b}
  have hzero : QuotientAddGroup.mk' S = 0 := by
    refine milnorKTwo_hom_ext fun a b ↦ ?_
    rw [AddMonoidHom.zero_apply, QuotientAddGroup.mk'_apply]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨a, b, rfl⟩)
  rw [eq_top_iff]
  intro x _
  have hx : QuotientAddGroup.mk' S x = 0 := DFunLike.congr_fun hzero x
  exact (QuotientAddGroup.eq_zero_iff _).mp hx

/-- Natural-power law in the first coordinate of `TauCeti.milnorSymbolTwo`:
$\{a^m, b\} = m \cdot \{a, b\}$. -/
theorem milnorSymbolTwo_pow_left (F : Type*) [Field F] (a b : Fˣ) (m : ℕ) :
    milnorSymbolTwo F (a ^ m) b = m • milnorSymbolTwo F a b := by
  induction m with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact add_left_cancel (a := milnorSymbolTwo F 1 b)
      (by rw [← milnorSymbolTwo_mul_left, one_mul, add_zero])
  | succ m ih =>
    rw [pow_succ, milnorSymbolTwo_mul_left, ih, succ_nsmul]

/-- Natural-power law in the second coordinate of `TauCeti.milnorSymbolTwo`:
$\{a, b^m\} = m \cdot \{a, b\}$. -/
theorem milnorSymbolTwo_pow_right (F : Type*) [Field F] (a b : Fˣ) (m : ℕ) :
    milnorSymbolTwo F a (b ^ m) = m • milnorSymbolTwo F a b := by
  induction m with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact add_left_cancel (a := milnorSymbolTwo F a 1)
      (by rw [← milnorSymbolTwo_mul_right, one_mul, add_zero])
  | succ m ih =>
    rw [pow_succ, milnorSymbolTwo_mul_right, ih, succ_nsmul]

/-- Integer-power law in the first coordinate of `TauCeti.milnorSymbolTwo`:
$\{a^k, b\} = k \cdot \{a, b\}$. -/
theorem milnorSymbolTwo_zpow_left (F : Type*) [Field F] (a b : Fˣ) (k : ℤ) :
    milnorSymbolTwo F (a ^ k) b = k • milnorSymbolTwo F a b := by
  let homL : Additive Fˣ →+ MilnorKGroup F 2 :=
    AddMonoidHom.mk' (fun u ↦ milnorSymbolTwo F (Additive.toMul u) b) fun u v ↦ by
      rw [toMul_add, milnorSymbolTwo_mul_left]
  simpa only [homL, AddMonoidHom.mk'_apply, toMul_zsmul, toMul_ofMul] using
    map_zsmul homL k (Additive.ofMul a)

/-- Integer-power law in the second coordinate of `TauCeti.milnorSymbolTwo`:
$\{a, b^k\} = k \cdot \{a, b\}$. -/
theorem milnorSymbolTwo_zpow_right (F : Type*) [Field F] (a b : Fˣ) (k : ℤ) :
    milnorSymbolTwo F a (b ^ k) = k • milnorSymbolTwo F a b := by
  let homR : Additive Fˣ →+ MilnorKGroup F 2 :=
    AddMonoidHom.mk' (fun v ↦ milnorSymbolTwo F a (Additive.toMul v)) fun u v ↦ by
      rw [toMul_add, milnorSymbolTwo_mul_right]
  simpa only [homR, AddMonoidHom.mk'_apply, toMul_zsmul, toMul_ofMul] using
    map_zsmul homR k (Additive.ofMul b)

/-- Canonical additive quotient projection
$K_2^{\mathrm{M}}(F) \to_+ K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$ onto
`QuotSMulTop (m : ℤ) (MilnorKGroup F 2)`. -/
@[expose]
noncomputable def quotMilnorKTwoMk (F : Type*) [Field F] (m : ℕ) :
    MilnorKGroup F 2 →+ QuotSMulTop (m : ℤ) (MilnorKGroup F 2) :=
  ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2))).mkQ.toAddMonoidHom

/-- `quotMilnorKTwoMk` evaluates on $x \in K_2^{\mathrm{M}}(F)$ as `Submodule.Quotient.mk x`. -/
theorem quotMilnorKTwoMk_apply (F : Type*) [Field F] (m : ℕ) (x : MilnorKGroup F 2) :
    quotMilnorKTwoMk F m x = Submodule.Quotient.mk x :=
  rfl

/-- The quotient projection `quotMilnorKTwoMk` is surjective. -/
theorem quotMilnorKTwoMk_surjective (F : Type*) [Field F] (m : ℕ) :
    Function.Surjective (quotMilnorKTwoMk F m) :=
  Submodule.mkQ_surjective _

/-- Every class in `QuotSMulTop (m : ℤ) (MilnorKGroup F 2)` is killed by scalar multiplication by
$m \in \mathbb{N}$. -/
theorem quotMilnorKTwoMk_nsmul_eq_zero (F : Type*) [Field F] (m : ℕ)
    (q : QuotSMulTop (m : ℤ) (MilnorKGroup F 2)) :
    m • q = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul x (m : ℤ) ⊤ trivial

/-- Integer-scalar annihilation $(m : \mathbb{Z}) \cdot q = 0$ in
`QuotSMulTop (m : ℤ) (MilnorKGroup F 2)`. -/
theorem quotMilnorKTwoMk_zsmul_eq_zero (F : Type*) [Field F] (m : ℕ)
    (q : QuotSMulTop (m : ℤ) (MilnorKGroup F 2)) :
    (m : ℤ) • q = 0 := by
  rw [natCast_zsmul, quotMilnorKTwoMk_nsmul_eq_zero]

/-- If $a \in (F^\times)^m$, then $\{a, b\}$ vanishes modulo $m K_2^{\mathrm{M}}(F)$. -/
theorem quotMilnorKTwoMk_eq_zero_of_mem_powerSubgroup_left
    {F : Type*} [Field F] {m : ℕ} {a : Fˣ} (ha : a ∈ powerSubgroup Fˣ m) (b : Fˣ) :
    quotMilnorKTwoMk F m (milnorSymbolTwo F a b) = 0 := by
  obtain ⟨c, rfl⟩ := (mem_powerSubgroup_iff _).mp ha
  rw [milnorSymbolTwo_pow_left, map_nsmul, quotMilnorKTwoMk_nsmul_eq_zero]

/-- If $b \in (F^\times)^m$, then $\{a, b\}$ vanishes modulo $m K_2^{\mathrm{M}}(F)$. -/
theorem quotMilnorKTwoMk_eq_zero_of_mem_powerSubgroup_right
    {F : Type*} [Field F] {m : ℕ} (a : Fˣ) {b : Fˣ} (hb : b ∈ powerSubgroup Fˣ m) :
    quotMilnorKTwoMk F m (milnorSymbolTwo F a b) = 0 := by
  obtain ⟨c, rfl⟩ := (mem_powerSubgroup_iff _).mp hb
  rw [milnorSymbolTwo_pow_right, map_nsmul, quotMilnorKTwoMk_nsmul_eq_zero]

/-- Two additive homomorphisms out of `QuotSMulTop (m : ℤ) (MilnorKGroup F 2)` agree whenever they
agree on the classes of all pure symbols $\{a, b\}$. -/
theorem quotMilnorKTwo_hom_ext {F B : Type*} [Field F] [AddCommGroup B] {m : ℕ}
    {f g : QuotSMulTop (m : ℤ) (MilnorKGroup F 2) →+ B}
    (h : ∀ a b : Fˣ,
      f (quotMilnorKTwoMk F m (milnorSymbolTwo F a b)) =
        g (quotMilnorKTwoMk F m (milnorSymbolTwo F a b))) :
    f = g := by
  have hcomp : f.comp (quotMilnorKTwoMk F m) = g.comp (quotMilnorKTwoMk F m) :=
    milnorKTwo_hom_ext h
  ext q
  obtain ⟨x, rfl⟩ := quotMilnorKTwoMk_surjective F m q
  exact DFunLike.congr_fun hcomp x

/-- Over a field $K$ containing a primitive $n$-th root of unity $\zeta$, cupping Kummer classes
along `kummerCupPairing ζ hζ` defines a multiplicative Steinberg symbol into
`Multiplicative (continuousCohomology 2 (muNRep n K))`. -/
theorem isSteinbergSymbol_kummerCup {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    IsSteinbergSymbol (fun a b : Kˣ ↦ Multiplicative.ofAdd
      ((kummerCupPairing ζ hζ).cup 1 1
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit b))) := by
  have hn : IsUnit (n : K) := hζ.neZero'.out.isUnit
  rw [isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · rw [kummerClass_mul, map_add, LinearMap.add_apply, ofAdd_add]
  · rw [kummerClass_mul, map_add, ofAdd_add]
  · have hab : (a : K) + (Units.mk0 ((1 : K) - a) h : Kˣ) = 1 := by
      simp only [Units.val_mk0, add_sub_cancel]
    rw [cup_kummerClass_eq_zero_of_add_eq_one (kummerCupPairing ζ hζ) hn hab, ofAdd_zero]

/-- **Cyclotomic Milnor--Galois cup homomorphism**
$K_2^{\mathrm{M}}(K) \to_+ H^2(G_K, \mu_n)$ sending $\{a, b\}$ to $(a) \smile_\zeta (b)$ along
`kummerCupPairing ζ hζ`, obtained from the universal Steinberg property of $K_2^{\mathrm{M}}(K)$. -/
@[expose]
noncomputable def cyclotomicMilnorCupHom {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    MilnorKGroup K 2 →+ continuousCohomology 2 (muNRep n K) :=
  (AddEquiv.additiveMultiplicative (continuousCohomology 2 (muNRep n K))).toAddMonoidHom.comp
    ((milnorKTwoHomEquiv K
      (Multiplicative (continuousCohomology 2 (muNRep n K)))).symm
        ⟨_, isSteinbergSymbol_kummerCup ζ hζ⟩)

/-- `cyclotomicMilnorCupHom ζ hζ` sends $\{a, b\}$ to the cup product of the Kummer classes of $a$
and $b$ along `kummerCupPairing ζ hζ`. -/
@[simp]
theorem cyclotomicMilnorCupHom_milnorSymbolTwo {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    cyclotomicMilnorCupHom ζ hζ (milnorSymbolTwo K a b) =
      (kummerCupPairing ζ hζ).cup 1 1
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit b) := by
  simp only [cyclotomicMilnorCupHom, AddMonoidHom.comp_apply,
    milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo]
  rfl

private lemma nsmul_h2_muNRep_eq_zero {K : Type*} [Field K] (m : ℕ)
    (y : continuousCohomology 2 (muNRep m K)) :
    m • y = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]

/-- Every value of `cyclotomicMilnorCupHom ζ hζ` is $n$-torsion in $H^2(G_K, \mu_n)$. -/
theorem nsmul_cyclotomicMilnorCupHom_eq_zero {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : MilnorKGroup K 2) :
    n • cyclotomicMilnorCupHom ζ hζ x = 0 :=
  nsmul_h2_muNRep_eq_zero n (cyclotomicMilnorCupHom ζ hζ x)

/-- Integer-scalar annihilation $(n : \mathbb{Z}) \cdot \text{cyclotomicMilnorCupHom}(x) = 0$. -/
theorem zsmul_cyclotomicMilnorCupHom_eq_zero {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : MilnorKGroup K 2) :
    (n : ℤ) • cyclotomicMilnorCupHom ζ hζ x = 0 := by
  rw [natCast_zsmul, nsmul_cyclotomicMilnorCupHom_eq_zero]

/-- **Tate's descended Milnor--Galois symbol**
$h_{K, n, \zeta} : K_2^{\mathrm{M}}(K) / n K_2^{\mathrm{M}}(K) \to_+ H^2(G_K, \mu_n)$ on
`QuotSMulTop (n : ℤ) (MilnorKGroup K 2)`. -/
@[expose]
noncomputable def cyclotomicMilnorCupModHom {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    QuotSMulTop (n : ℤ) (MilnorKGroup K 2) →+ continuousCohomology 2 (muNRep n K) :=
  (Submodule.liftQ ((n : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup K 2)))
    (cyclotomicMilnorCupHom ζ hζ).toIntLinearMap (by
      intro y hy
      rw [Submodule.mem_smul_pointwise_iff_exists] at hy
      obtain ⟨x, -, rfl⟩ := hy
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_zsmul,
        zsmul_cyclotomicMilnorCupHom_eq_zero])).toAddMonoidHom

/-- Evaluation of `cyclotomicMilnorCupModHom ζ hζ` on a quotient representative
`Submodule.Quotient.mk x`. -/
@[simp]
theorem cyclotomicMilnorCupModHom_mk {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : MilnorKGroup K 2) :
    cyclotomicMilnorCupModHom ζ hζ (Submodule.Quotient.mk x) =
      cyclotomicMilnorCupHom ζ hζ x :=
  rfl

/-- Evaluation of `cyclotomicMilnorCupModHom ζ hζ` along `quotMilnorKTwoMk K n`. -/
theorem cyclotomicMilnorCupModHom_quotMilnorKTwoMk {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : MilnorKGroup K 2) :
    cyclotomicMilnorCupModHom ζ hζ (quotMilnorKTwoMk K n x) =
      cyclotomicMilnorCupHom ζ hζ x :=
  rfl

/-- `cyclotomicMilnorCupModHom ζ hζ` composed with `quotMilnorKTwoMk K n` recovers
`cyclotomicMilnorCupHom ζ hζ`. -/
theorem cyclotomicMilnorCupModHom_comp_quotMilnorKTwoMk {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    (cyclotomicMilnorCupModHom ζ hζ).comp (quotMilnorKTwoMk K n) =
      cyclotomicMilnorCupHom ζ hζ :=
  rfl

/-- Explicit evaluation of `cyclotomicMilnorCupModHom ζ hζ` on the mod-$n$ class of a pure Milnor
symbol $\{a, b\}$. -/
theorem cyclotomicMilnorCupModHom_milnorSymbolTwo {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ) :
    cyclotomicMilnorCupModHom ζ hζ (quotMilnorKTwoMk K n (milnorSymbolTwo K a b)) =
      (kummerCupPairing ζ hζ).cup 1 1
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit b) :=
  cyclotomicMilnorCupHom_milnorSymbolTwo ζ hζ a b

/-- Over any field $K$ in which $2 \neq 0$, the element $-1 \in K$ is a primitive square root of
unity. -/
theorem isPrimitiveRoot_neg_one_two {K : Type*} [Field K] [NeZero (2 : K)] :
    IsPrimitiveRoot (-1 : K) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by omega⟩
  · have hodd : (-1 : K) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rw [hodd] at hl
    have htwo : (2 : K) = 0 := by linear_combination -hl
    exact absurd htwo (NeZero.ne (2 : K))

end MilnorDescent

/-! ### Prime-Power Surjectivity of Tate's Local Galois Symbol on Nonarchimedean Local Fields -/

section NonarchimedeanSurjectivity

/-- Over any discrete valuation ring $R$ with fraction field $K$, prime $p$, and $n \ge 1$, if
$\varpi \in R$ is an irreducible uniformizer lifted to $u = \iota(\varpi) \in K^\times$, then
$u^{p^{n-1}} \notin (K^\times)^{p^n}$. -/
theorem pow_pred_not_mem_powerSubgroup_of_irreducible
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    Units.mk0 (algebraMap R K ϖ) hπ ^ (p ^ (n - 1)) ∉ powerSubgroup Kˣ (p ^ n) := by
  intro hmem
  obtain ⟨c, hc⟩ := (mem_powerSubgroup_iff _).mp hmem
  have hv := congrArg (dvrAddVal R) hc
  rw [dvrAddVal_pow, dvrAddVal_pow, dvrAddVal_irreducible R hϖ hπ, mul_one] at hv
  have hdvd_int : ((p ^ n : ℕ) : ℤ) ∣ ((p ^ (n - 1) : ℕ) : ℤ) :=
    ⟨dvrAddVal R c, hv.symm⟩
  have hdvd_nat : p ^ n ∣ p ^ (n - 1) := Int.natCast_dvd_natCast.mp hdvd_int
  have hle : p ^ n ≤ p ^ (n - 1) := Nat.le_of_dvd (pow_pos hp.out.pos _) hdvd_nat
  have hn_le : n ≤ n - 1 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
  omega

/-- Over a nonarchimedean local field $K$, for any prime $p$, $n \ge 1$, and uniformizer
$u \in K^\times$, the power $u^{p^{n-1}}$ does not lie in $(K^\times)^{p^n}$. -/
theorem pow_pred_not_mem_powerSubgroup_of_isUniformizer
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {u : Kˣ} (hu : IsUniformizer K u) :
    u ^ (p ^ (n - 1)) ∉ powerSubgroup Kˣ (p ^ n) := by
  obtain ⟨ϖ, hϖ, hϖu⟩ := (isUniformizer_iff_exists_irreducible K u).mp hu
  have hπ : algebraMap 𝒪[K] K ϖ ≠ 0 := by
    rw [show algebraMap 𝒪[K] K ϖ = (ϖ : K) from rfl, hϖu]
    exact u.ne_zero
  have hu_eq : u = Units.mk0 (algebraMap 𝒪[K] K ϖ) hπ := Units.ext hϖu.symm
  rw [hu_eq]
  exact pow_pred_not_mem_powerSubgroup_of_irreducible 𝒪[K] p hn hϖ hπ

/-- Every nonarchimedean local field $K$ possesses a uniformizer unit $u \in K^\times$ whose power
$u^{p^{n-1}}$ is not a $p^n$-th power in $K^\times$ whenever $p$ is prime and $n \ge 1$. -/
theorem exists_pow_pred_not_mem_powerSubgroup
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : Kˣ, u ^ (p ^ (n - 1)) ∉ powerSubgroup Kˣ (p ^ n) := by
  obtain ⟨u, hu⟩ := exists_isUniformizer K
  exact ⟨u, pow_pred_not_mem_powerSubgroup_of_isUniformizer p hn hu⟩

/-- For $p$ prime and $n \ge 1$, an element $x \in \mathbb{Z}/p^n\mathbb{Z}$ satisfying
$p^{n-1} \cdot x \neq 0$ is a unit of the ring $\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem isUnit_zmod_prime_pow_of_pow_pred_nsmul_ne_zero
    {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {x : ZMod (p ^ n)}
    (hx : p ^ (n - 1) • x ≠ 0) :
    IsUnit x := by
  have hcop : Nat.Coprime x.val (p ^ n) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < n), Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    rintro ⟨q, hq⟩
    apply hx
    have hx_eq : x = ((p * q : ℕ) : ZMod (p ^ n)) := by
      rw [← hq, ZMod.natCast_zmod_val]
    have hpow : p ^ (n - 1) * (p * q) = p ^ n * q := by
      calc
        p ^ (n - 1) * (p * q) = (p ^ (n - 1) * p) * q := (mul_assoc _ _ _).symm
        _ = p ^ (n - 1 + 1) * q := by rw [← pow_succ]
        _ = p ^ n * q := by rw [Nat.sub_add_cancel hn]
    rw [hx_eq, nsmul_eq_mul, ← Nat.cast_mul, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hu : IsUnit (x.val : ZMod (p ^ n)) := (ZMod.unitOfCoprime x.val hcop).isUnit
  rwa [ZMod.natCast_zmod_val] at hu

/-- For $p$ prime and $n \ge 1$, any $x \in \mathbb{Z}/p^n\mathbb{Z}$ with $p^{n-1} \cdot x \neq 0$
generates $\mathbb{Z}/p^n\mathbb{Z}$ additively. -/
theorem zmultiples_eq_top_of_pow_pred_nsmul_ne_zero
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {x : ZMod (p ^ n)}
    (hx : p ^ (n - 1) • x ≠ 0) :
    AddSubgroup.zmultiples x = ⊤ := by
  have hu : IsUnit x := isUnit_zmod_prime_pow_of_pow_pred_nsmul_ne_zero hn hx
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  rw [eq_top_iff]
  intro y _
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y * b)
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul, hk, mul_assoc, mul_comm b x, hb, mul_one]

/-- Over a nonarchimedean local field $K$ containing a primitive $p^n$-th root of unity $\zeta$
($n \ge 1$), for any additive equivalence `tr : H²(G_K, μ_{p^n}) ≃+ ZMod (p^n)` there exist units
$a, u \in K^\times$ whose local symbol $(a, u)$ satisfies $p^{n-1} \cdot (a, u) \neq 0$ in
$\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem exists_pow_pred_nsmul_localSymbol_ne_zero
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (tr : continuousCohomology 2 (muNRep (p ^ n) K) ≃+ ZMod (p ^ n)) :
    ∃ a u : Kˣ,
      p ^ (n - 1) •
        localSymbol (kummerCupPairing ζ hζ) tr
          (kummerClass K hζ.neZero'.out.isUnit a)
          (kummerClass K hζ.neZero'.out.isUnit u) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_pow_pred_not_mem_powerSubgroup K p hn
  have hnot : ¬ ∀ a : Kˣ,
      localSymbol (kummerCupPairing ζ hζ) tr
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit (u ^ (p ^ (n - 1)))) = 0 := by
    rwa [forall_localSymbol_kummerClass_eq_zero_iff hζ tr (u ^ (p ^ (n - 1)))]
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  refine ⟨a, u, ?_⟩
  rwa [kummerClass_pow, map_nsmul] at ha

/-- **Normalized local Milnor--Brauer invariant homomorphism**
$K_2^{\mathrm{M}}(K) / m K_2^{\mathrm{M}}(K) \to_+ \mathbb{Z}/m\mathbb{Z}$ over a nonarchimedean
local field $K$ containing a primitive $m$-th root of unity $\zeta$, obtained by composing
`cyclotomicMilnorCupModHom ζ hζ` with the Frobenius-normalized Brauer invariant identification
`h2MuEquivZMod` built from `h2MuToBr` and `invMap K : Br K ≃+ AddCircle (1 : ℚ)`. -/
@[expose]
noncomputable def localMilnorInvariantHom
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {m : ℕ} [NeZero m] (ζ : K) (hζ : IsPrimitiveRoot ζ m) :
    QuotSMulTop (m : ℤ) (MilnorKGroup K 2) →+ ZMod m :=
  (h2MuEquivZMod K hζ.neZero'.out.isUnit).toAddMonoidHom.comp
    (cyclotomicMilnorCupModHom ζ hζ)

/-- Unfolding of `localMilnorInvariantHom` via `h2MuEquivZMod` and `cyclotomicMilnorCupModHom`. -/
theorem localMilnorInvariantHom_apply
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {m : ℕ} [NeZero m] (ζ : K) (hζ : IsPrimitiveRoot ζ m)
    (q : QuotSMulTop (m : ℤ) (MilnorKGroup K 2)) :
    localMilnorInvariantHom ζ hζ q =
      h2MuEquivZMod K hζ.neZero'.out.isUnit (cyclotomicMilnorCupModHom ζ hζ q) :=
  rfl

/-- Arithmetic normalization of `localMilnorInvariantHom`: embedding its value in
$\mathbb{Q}/\mathbb{Z}$ via `ZMod.toRatAddCircle` recovers the local Brauer invariant `invMap K`
of the Kummer-cup class in $\mathrm{Br}(K)$. -/
@[simp]
theorem toRatAddCircle_localMilnorInvariantHom
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {m : ℕ} [NeZero m] (ζ : K) (hζ : IsPrimitiveRoot ζ m)
    (q : QuotSMulTop (m : ℤ) (MilnorKGroup K 2)) :
    ZMod.toRatAddCircle m (localMilnorInvariantHom ζ hζ q) =
      invMap K (h2MuToBr m K (cyclotomicMilnorCupModHom ζ hζ q)) :=
  toRatAddCircle_h2MuEquivZMod K hζ.neZero'.out.isUnit (cyclotomicMilnorCupModHom ζ hζ q)

/-- On the mod-$m$ class of $\{a, b\}$, `localMilnorInvariantHom` evaluates to the cohomological
local Hilbert symbol along `kummerCupPairing ζ hζ` and `h2MuEquivZMod`. -/
theorem localMilnorInvariantHom_milnorSymbolTwo
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {m : ℕ} [NeZero m] (ζ : K) (hζ : IsPrimitiveRoot ζ m) (a b : Kˣ) :
    localMilnorInvariantHom ζ hζ (quotMilnorKTwoMk K m (milnorSymbolTwo K a b)) =
      localSymbol (kummerCupPairing ζ hζ) (h2MuEquivZMod K hζ.neZero'.out.isUnit)
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit b) := by
  rw [localMilnorInvariantHom_apply, cyclotomicMilnorCupModHom_milnorSymbolTwo, localSymbol_apply]

/-- **Unconditional Surjectivity of Tate's Local Galois Symbol on Nonarchimedean Local Fields**:
for every nonarchimedean local field $K$, prime $p$, natural number $n \in \mathbb{N}$, and
primitive $p^n$-th root of unity $\zeta \in K$, the descended Milnor--Galois homomorphism
$h_{K, p^n, \zeta} : K_2^{\mathrm{M}}(K) / p^n K_2^{\mathrm{M}}(K) \to H^2(G_K, \mu_{p^n})$ is
surjective. -/
theorem cyclotomicMilnorCupModHom_surjective
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Function.Surjective (cyclotomicMilnorCupModHom ζ hζ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · intro y
    refine ⟨0, ?_⟩
    have hy0 : (1 : ℕ) • y = 0 := nsmul_h2_muNRep_eq_zero (p ^ 0) y
    rw [one_nsmul] at hy0
    rw [map_zero, hy0]
  · let tr : continuousCohomology 2 (muNRep (p ^ n) K) ≃+ ZMod (p ^ n) :=
      h2MuEquivZMod K hζ.neZero'.out.isUnit
    obtain ⟨a, u, hne⟩ := exists_pow_pred_nsmul_localSymbol_ne_zero K hn_pos hζ tr
    have htop :
        AddSubgroup.zmultiples
          (localSymbol (kummerCupPairing ζ hζ) tr
            (kummerClass K hζ.neZero'.out.isUnit a)
            (kummerClass K hζ.neZero'.out.isUnit u)) = ⊤ :=
      zmultiples_eq_top_of_pow_pred_nsmul_ne_zero hn_pos hne
    intro y
    have hmem : tr y ∈ AddSubgroup.zmultiples
        (localSymbol (kummerCupPairing ζ hζ) tr
          (kummerClass K hζ.neZero'.out.isUnit a)
          (kummerClass K hζ.neZero'.out.isUnit u)) := by
      rw [htop]
      exact AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨quotMilnorKTwoMk K (p ^ n) (k • milnorSymbolTwo K a u), ?_⟩
    apply tr.injective
    rw [map_zsmul, map_zsmul, map_zsmul, cyclotomicMilnorCupModHom_milnorSymbolTwo,
      ← localSymbol_apply, hk]

/-- Unprojected prime-power surjectivity of
`cyclotomicMilnorCupHom ζ hζ : K_2^M(K) →+ H²(G_K, μ_{p^n})` over any nonarchimedean local field
$K$. -/
theorem cyclotomicMilnorCupHom_surjective
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Function.Surjective (cyclotomicMilnorCupHom ζ hζ) :=
  (cyclotomicMilnorCupModHom_surjective ζ hζ).comp (quotMilnorKTwoMk_surjective K (p ^ n))

/-- Surjectivity of the Brauer-normalized local symbol homomorphism
`localMilnorInvariantHom ζ hζ : K_2^M(K) / p^n →+ ZMod (p^n)` for every prime power $p^n$. -/
theorem localMilnorInvariantHom_surjective
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Function.Surjective (localMilnorInvariantHom ζ hζ) :=
  (h2MuEquivZMod K hζ.neZero'.out.isUnit).surjective.comp
    (cyclotomicMilnorCupModHom_surjective ζ hζ)

/-- Over any nonarchimedean local field $K$ in which $2 \neq 0$ (in particular every
characteristic-$0$ nonarchimedean local field), the quadratic Milnor--Galois symbol
$h_{K, 2, -1} : K_2^{\mathrm{M}}(K) / 2 K_2^{\mathrm{M}}(K) \to H^2(G_K, \mu_2)$ is surjective. -/
theorem cyclotomicMilnorCupModHom_two_surjective
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [NeZero (2 : K)] :
    Function.Surjective (cyclotomicMilnorCupModHom (-1 : K) isPrimitiveRoot_neg_one_two) :=
  cyclotomicMilnorCupModHom_surjective (p := 2) (n := 1) (-1 : K) isPrimitiveRoot_neg_one_two

end NonarchimedeanSurjectivity

/-! ### Complete Mod-$2$ Bijectivity on Real Closed Fields and $H^2(G_{\mathbb{R}}, \mu_2)$ -/

section RealClosedBijectivity

/-- Every element of `QuotSMulTop (2 : ℤ) (MilnorKGroup F 2)` equals its own negation. -/
theorem quotMilnorKTwoMk_two_neg {F : Type*} [Field F]
    (q : QuotSMulTop (2 : ℤ) (MilnorKGroup F 2)) :
    -q = q := by
  have h2 : q + q = 0 := by
    simpa only [two_nsmul] using quotMilnorKTwoMk_nsmul_eq_zero F 2 q
  exact neg_eq_iff_add_eq_zero.mpr h2

/-- Over an ordered real closed field $R$, if $u > 0$ then $\{u, v\}$ vanishes in
$K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ because $u$ is a square in $R^\times$. -/
theorem quotMilnorKTwoMk_two_milnorSymbolTwo_pos_left
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {u : Rˣ} (hu : 0 < (u : R)) (v : Rˣ) :
    quotMilnorKTwoMk R 2 (milnorSymbolTwo R u v) = 0 := by
  obtain ⟨s, hs⟩ := (isSquare_units_iff_pos_of_isRealClosed u).mpr hu
  have hmem : u ∈ powerSubgroup Rˣ 2 :=
    (mem_powerSubgroup_iff _).mpr ⟨s, by rw [sq, hs.symm]⟩
  exact quotMilnorKTwoMk_eq_zero_of_mem_powerSubgroup_left hmem v

/-- Over an ordered real closed field $R$, if $v > 0$ then $\{u, v\}$ vanishes in
$K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ because $v$ is a square in $R^\times$. -/
theorem quotMilnorKTwoMk_two_milnorSymbolTwo_pos_right
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (u : Rˣ) {v : Rˣ} (hv : 0 < (v : R)) :
    quotMilnorKTwoMk R 2 (milnorSymbolTwo R u v) = 0 := by
  obtain ⟨s, hs⟩ := (isSquare_units_iff_pos_of_isRealClosed v).mpr hv
  have hmem : v ∈ powerSubgroup Rˣ 2 :=
    (mem_powerSubgroup_iff _).mpr ⟨s, by rw [sq, hs.symm]⟩
  exact quotMilnorKTwoMk_eq_zero_of_mem_powerSubgroup_right u hmem

/-- Over an ordered real closed field $R$, if $u < 0$ and $v < 0$, then the class of $\{u, v\}$ in
$K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ equals the class of $\{-1, -1\}$. -/
theorem quotMilnorKTwoMk_two_milnorSymbolTwo_neg
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {u v : Rˣ} (hu : (u : R) < 0) (hv : (v : R) < 0) :
    quotMilnorKTwoMk R 2 (milnorSymbolTwo R u v) =
      quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1)) := by
  have hu_pos : 0 < ((-u : Rˣ) : R) := by
    rw [Units.val_neg]
    exact neg_pos.mpr hu
  have hv_pos : 0 < ((-v : Rˣ) : R) := by
    rw [Units.val_neg]
    exact neg_pos.mpr hv
  have hu_decomp : u = (-1 : Rˣ) * (-u) := Units.ext (by simp)
  have hv_decomp : v = (-1 : Rˣ) * (-v) := Units.ext (by simp)
  calc
    quotMilnorKTwoMk R 2 (milnorSymbolTwo R u v)
      = quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) v) +
          quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-u) v) := by
          conv_lhs => rw [hu_decomp]
          rw [milnorSymbolTwo_mul_left, map_add]
    _ = quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) v) := by
          rw [quotMilnorKTwoMk_two_milnorSymbolTwo_pos_left hu_pos, add_zero]
    _ = quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1)) +
          quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-v)) := by
          conv_lhs => rw [hv_decomp]
          rw [milnorSymbolTwo_mul_right, map_add]
    _ = quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1)) := by
          rw [quotMilnorKTwoMk_two_milnorSymbolTwo_pos_right (-1) hv_pos, add_zero]

/-- Closed sign formula for pure symbols in $K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ over an
ordered real closed field $R$. -/
theorem quotMilnorKTwoMk_two_milnorSymbolTwo_of_isRealClosed
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (u v : Rˣ) :
    quotMilnorKTwoMk R 2 (milnorSymbolTwo R u v) =
      if (u : R) < 0 ∧ (v : R) < 0 then
        quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1))
      else 0 := by
  split_ifs with h
  · exact quotMilnorKTwoMk_two_milnorSymbolTwo_neg h.1 h.2
  · rw [not_and_or] at h
    rcases h with hu | hv
    · have hu_pos : 0 < (u : R) := lt_of_le_of_ne (not_lt.mp hu) u.ne_zero.symm
      exact quotMilnorKTwoMk_two_milnorSymbolTwo_pos_left hu_pos v
    · have hv_pos : 0 < (v : R) := lt_of_le_of_ne (not_lt.mp hv) v.ne_zero.symm
      exact quotMilnorKTwoMk_two_milnorSymbolTwo_pos_right u hv_pos

/-- Over an ordered real closed field $R$, the quotient
$K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ is cyclic, generated by the class of $\{-1, -1\}$. -/
theorem zmultiples_neg_one_symbol_eq_top_of_isRealClosed
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    AddSubgroup.zmultiples (quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1))) = ⊤ := by
  let g : QuotSMulTop (2 : ℤ) (MilnorKGroup R 2) :=
    quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1))
  have hle : (⊤ : AddSubgroup (MilnorKGroup R 2)) ≤
      (AddSubgroup.zmultiples g).comap (quotMilnorKTwoMk R 2) := by
    rw [← addSubgroup_closure_milnorSymbolTwo_eq_top R, AddSubgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap,
      quotMilnorKTwoMk_two_milnorSymbolTwo_of_isRealClosed]
    split_ifs
    · exact AddSubgroup.mem_zmultiples g
    · exact AddSubgroup.zero_mem _
  rw [eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := quotMilnorKTwoMk_surjective R 2 q
  exact hle (AddSubgroup.mem_top x)

/-- Every element of $K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ over an ordered real closed field
$R$ is either $0$ or the class of $\{-1, -1\}$. -/
theorem eq_zero_or_eq_neg_one_symbol_of_isRealClosed
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (q : QuotSMulTop (2 : ℤ) (MilnorKGroup R 2)) :
    q = 0 ∨ q = quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1)) := by
  have hmem : q ∈ AddSubgroup.zmultiples
      (quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1))) := by
    rw [zmultiples_neg_one_symbol_eq_top_of_isRealClosed R]
    exact AddSubgroup.mem_top q
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have h2g : (2 : ℤ) • quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1)) = 0 :=
    quotMilnorKTwoMk_zsmul_eq_zero R 2 _
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [mul_comm, mul_zsmul, h2g, zsmul_zero]
  · right
    rw [add_zsmul, mul_comm, mul_zsmul, h2g, zsmul_zero, zero_add, one_zsmul]

/-- **Steinberg Symbol Theorem on Real Closed Fields**: over any ordered real closed field $R$, the
norm-equation Hilbert symbol `hilbertSymbol (K := R)` is a Steinberg symbol. -/
theorem isSteinbergSymbol_hilbertSymbol_of_isRealClosed
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    IsSteinbergSymbol (hilbertSymbol (K := R)) := by
  rw [isSteinbergSymbol_iff]
  refine ⟨hilbertSymbol_mul_left_of_isRealClosed, hilbertSymbol_mul_right_of_isRealClosed,
    fun a h ↦ ?_⟩
  rw [hilbertSymbol_eq_one_iff_pos_of_isRealClosed, Units.val_mk0]
  rcases lt_or_gt_of_ne a.ne_zero with ha_neg | ha_pos
  · right
    linarith
  · left
    exact ha_pos

/-- Unprojected Hilbert homomorphism $K_2^{\mathrm{M}}(R) \to_+ \mathbb{Z}/2\mathbb{Z}$ over an
ordered real closed field $R$, sending $\{a, b\}$ to $1$ if $(a, b)_R = -1$ and to $0$ otherwise. -/
@[expose]
noncomputable def realClosedHilbertHom
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    MilnorKGroup R 2 →+ ZMod 2 :=
  (AddMonoidHom.mk' (fun x : Additive ℤˣ ↦ if Additive.toMul x = 1 then (0 : ZMod 2) else 1)
    (fun x y ↦ by
      rw [toMul_add]
      rcases Int.units_eq_one_or (Additive.toMul x) with hx | hx
      · rcases Int.units_eq_one_or (Additive.toMul y) with hy | hy
        · simp [hx, hy]
        · simp [hx, hy]
      · rcases Int.units_eq_one_or (Additive.toMul y) with hy | hy
        · simp [hx, hy]
        · rw [hx, hy]
          decide)).comp
    ((milnorKTwoHomEquiv R ℤˣ).symm
      ⟨hilbertSymbol, isSteinbergSymbol_hilbertSymbol_of_isRealClosed R⟩)

/-- `realClosedHilbertHom R` sends $\{a, b\}$ to $1 \in \mathbb{Z}/2\mathbb{Z}$ when both $a < 0$
and $b < 0$, and to $0$ otherwise. -/
@[simp]
theorem realClosedHilbertHom_milnorSymbolTwo
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (a b : Rˣ) :
    realClosedHilbertHom R (milnorSymbolTwo R a b) =
      if (a : R) < 0 ∧ (b : R) < 0 then 1 else 0 := by
  by_cases h : (a : R) < 0 ∧ (b : R) < 0
  · simp [realClosedHilbertHom, hilbertSymbol_of_isRealClosed, h]
  · simp [realClosedHilbertHom, hilbertSymbol_of_isRealClosed, h]

/-- Every value of `realClosedHilbertHom R` is $2$-torsion in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem two_nsmul_realClosedHilbertHom_eq_zero
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (x : MilnorKGroup R 2) :
    2 • realClosedHilbertHom R x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]

/-- **Descended real-closed Hilbert homomorphism**
$K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R) \to_+ \mathbb{Z}/2\mathbb{Z}$ over an ordered real
closed field $R$. -/
@[expose]
noncomputable def realClosedHilbertModHom
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    QuotSMulTop (2 : ℤ) (MilnorKGroup R 2) →+ ZMod 2 :=
  (Submodule.liftQ ((2 : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup R 2)))
    (realClosedHilbertHom R).toIntLinearMap (by
      intro y hy
      rw [Submodule.mem_smul_pointwise_iff_exists] at hy
      obtain ⟨x, -, rfl⟩ := hy
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_zsmul]
      simpa only [ofNat_zsmul] using two_nsmul_realClosedHilbertHom_eq_zero R x)).toAddMonoidHom

/-- Evaluation of `realClosedHilbertModHom R` on `Submodule.Quotient.mk x`. -/
@[simp]
theorem realClosedHilbertModHom_mk
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (x : MilnorKGroup R 2) :
    realClosedHilbertModHom R (Submodule.Quotient.mk x) = realClosedHilbertHom R x :=
  rfl

/-- Evaluation of `realClosedHilbertModHom R` on the mod-$2$ class of $\{a, b\}$. -/
theorem realClosedHilbertModHom_milnorSymbolTwo
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (a b : Rˣ) :
    realClosedHilbertModHom R (quotMilnorKTwoMk R 2 (milnorSymbolTwo R a b)) =
      if (a : R) < 0 ∧ (b : R) < 0 then 1 else 0 :=
  realClosedHilbertHom_milnorSymbolTwo R a b

/-- `realClosedHilbertModHom R` evaluates to $1 \in \mathbb{Z}/2\mathbb{Z}$ at the class of
$\{-1, -1\}$. -/
theorem realClosedHilbertModHom_neg_one_symbol
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    realClosedHilbertModHom R (quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1))) = 1 := by
  rw [realClosedHilbertModHom_milnorSymbolTwo]
  split_ifs with h
  · rfl
  · exact absurd ⟨by simp, by simp⟩ h

/-- `realClosedHilbertModHom R` is bijective over every ordered real closed field $R$. -/
theorem realClosedHilbertModHom_bijective
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    Function.Bijective (realClosedHilbertModHom R) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    rcases eq_zero_or_eq_neg_one_symbol_of_isRealClosed q with rfl | rfl
    · rfl
    · rw [realClosedHilbertModHom_neg_one_symbol] at hq
      exact absurd hq one_ne_zero
  · intro z
    have hz : z = 0 ∨ z = 1 := by
      revert z
      decide
    rcases hz with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨quotMilnorKTwoMk R 2 (milnorSymbolTwo R (-1) (-1)),
        realClosedHilbertModHom_neg_one_symbol R⟩

/-- **Real Closed Mod-$2$ Milnor--Hilbert Isomorphism**: for any ordered real closed field $R$,
$K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R) \simeq_+ \mathbb{Z}/2\mathbb{Z}$ canonically via the
real Hilbert symbol. -/
@[expose]
noncomputable def realClosedHilbertModEquiv
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    QuotSMulTop (2 : ℤ) (MilnorKGroup R 2) ≃+ ZMod 2 :=
  AddEquiv.ofBijective (realClosedHilbertModHom R) (realClosedHilbertModHom_bijective R)

/-- Coercion of `realClosedHilbertModEquiv R` agrees with `realClosedHilbertModHom R`. -/
@[simp]
theorem realClosedHilbertModEquiv_apply
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (q : QuotSMulTop (2 : ℤ) (MilnorKGroup R 2)) :
    realClosedHilbertModEquiv R q = realClosedHilbertModHom R q :=
  rfl

/-- Over any ordered real closed field $R$, $K_2^{\mathrm{M}}(R) / 2 K_2^{\mathrm{M}}(R)$ has
cardinality $2$. -/
theorem natCard_quotSMulTop_two_milnorK2_of_isRealClosed
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    Nat.card (QuotSMulTop (2 : ℤ) (MilnorKGroup R 2)) = 2 :=
  (Nat.card_congr (realClosedHilbertModEquiv R).toEquiv).trans (Nat.card_zmod 2)

/-- Over $\mathbb{R}$, the Kummer-to-Brauer map `h2MuToBr 2 ℝ : H²(G_ℝ, μ_2) →+ Br ℝ` is
bijective because $\mathrm{Br}(\mathbb{R}) \simeq_+ \mathbb{Z}/2\mathbb{Z}$ is entirely
$2$-torsion. -/
theorem h2MuToBr_two_real_bijective :
    Function.Bijective (h2MuToBr 2 ℝ) := by
  have hn : IsUnit ((2 : ℕ) : ℝ) := by norm_num
  refine ⟨h2MuToBr_injective 2 ℝ hn, fun x ↦ (h2MuToBr_range 2 ℝ hn x).mpr ?_⟩
  apply realInvEquiv.injective
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]

/-- Canonical additive equivalence $H^2(G_{\mathbb{R}}, \mu_2) \simeq_+ \mathbb{Z}/2\mathbb{Z}$
obtained by composing `h2MuToBr 2 ℝ` with the real Brauer invariant `realInvEquiv`. -/
@[expose]
noncomputable def realH2MuTwoEquivZMod :
    continuousCohomology 2 (muNRep 2 ℝ) ≃+ ZMod 2 :=
  (AddEquiv.ofBijective (h2MuToBr 2 ℝ) h2MuToBr_two_real_bijective).trans realInvEquiv

/-- Evaluation of `realH2MuTwoEquivZMod` via `realInvEquiv` and `h2MuToBr 2 ℝ`. -/
@[simp]
theorem realH2MuTwoEquivZMod_apply (y : continuousCohomology 2 (muNRep 2 ℝ)) :
    realH2MuTwoEquivZMod y = realInvEquiv (h2MuToBr 2 ℝ y) :=
  rfl

/-- Over $\mathbb{R}$, Tate's descended Milnor--Galois symbol maps the class of $\{-1, -1\}$ to a
nonzero cohomology class in $H^2(G_{\mathbb{R}}, \mu_2)$. -/
theorem cyclotomicMilnorCupModHom_neg_one_ne_zero_real :
    cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two
      (quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ (-1) (-1))) ≠ 0 := by
  rw [cyclotomicMilnorCupModHom_milnorSymbolTwo, Ne,
    cup_kummerClass_eq_zero_iff_of_ringEquiv_real (-1 : ℝˣ) (-1 : ℝˣ) (RingEquiv.refl ℝ)
      isPrimitiveRoot_neg_one_two isPrimitiveRoot_neg_one_two.neZero'.out.isUnit]
  norm_num

/-- Injectivity of Tate's quadratic Milnor--Galois symbol on $\mathbb{R}$. -/
theorem cyclotomicMilnorCupModHom_real_injective :
    Function.Injective (cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rcases eq_zero_or_eq_neg_one_symbol_of_isRealClosed q with rfl | rfl
  · rfl
  · exact absurd hq cyclotomicMilnorCupModHom_neg_one_ne_zero_real

/-- **Complete Bijectivity of Tate's Quadratic Galois Symbol over $\mathbb{R}$**: the descended
cup-product homomorphism
$h_{\mathbb{R}, 2} : K_2^{\mathrm{M}}(\mathbb{R}) / 2 K_2^{\mathrm{M}}(\mathbb{R}) \to
H^2(G_{\mathbb{R}}, \mu_2)$ is bijective. -/
theorem cyclotomicMilnorCupModHom_real_bijective :
    Function.Bijective (cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two) := by
  let _ : Finite (QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)) :=
    Finite.of_equiv (ZMod 2) (realClosedHilbertModEquiv ℝ).symm.toEquiv
  let _ : Finite (continuousCohomology 2 (muNRep 2 ℝ)) :=
    Finite.of_equiv (ZMod 2) realH2MuTwoEquivZMod.symm.toEquiv
  refine cyclotomicMilnorCupModHom_real_injective.bijective_of_nat_card_le ?_
  rw [Nat.card_congr realH2MuTwoEquivZMod.toEquiv, Nat.card_zmod]
  change 2 ≤ Nat.card (QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2))
  rw [natCard_quotSMulTop_two_milnorK2_of_isRealClosed ℝ]

/-- Canonical additive equivalence
$K_2^{\mathrm{M}}(\mathbb{R}) / 2 K_2^{\mathrm{M}}(\mathbb{R}) \simeq_+ H^2(G_{\mathbb{R}}, \mu_2)$
packaging `cyclotomicMilnorCupModHom_real_bijective`. -/
@[expose]
noncomputable def cyclotomicMilnorCupModEquivReal :
    QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2) ≃+ continuousCohomology 2 (muNRep 2 ℝ) :=
  AddEquiv.ofBijective (cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two)
    cyclotomicMilnorCupModHom_real_bijective

/-- Evaluation of `cyclotomicMilnorCupModEquivReal` agrees with `cyclotomicMilnorCupModHom`. -/
@[simp]
theorem cyclotomicMilnorCupModEquivReal_apply
    (q : QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)) :
    cyclotomicMilnorCupModEquivReal q =
      cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two q :=
  rfl

/-- Compatibility of the real Milnor--Galois isomorphism with the real Brauer invariant:
`realH2MuTwoEquivZMod ∘ cyclotomicMilnorCupModEquivReal = realClosedHilbertModEquiv ℝ`. -/
theorem realH2MuTwoEquivZMod_comp_cyclotomicMilnorCupModEquivReal :
    cyclotomicMilnorCupModEquivReal.trans realH2MuTwoEquivZMod =
      realClosedHilbertModEquiv ℝ := by
  apply AddEquiv.toAddMonoidHom_injective
  refine quotMilnorKTwo_hom_ext fun a b ↦ ?_
  change realH2MuTwoEquivZMod
      (cyclotomicMilnorCupModEquivReal (quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ a b))) =
    realClosedHilbertModEquiv ℝ (quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ a b))
  rw [cyclotomicMilnorCupModEquivReal_apply, realClosedHilbertModEquiv_apply,
    realClosedHilbertModHom_milnorSymbolTwo]
  split_ifs with h
  · have hne : realH2MuTwoEquivZMod
        (cyclotomicMilnorCupModHom (-1 : ℝ) isPrimitiveRoot_neg_one_two
          (quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ a b))) ≠ 0 := by
      rw [quotMilnorKTwoMk_two_milnorSymbolTwo_neg h.1 h.2, Ne, AddEquiv.map_eq_zero_iff]
      exact cyclotomicMilnorCupModHom_neg_one_ne_zero_real
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (hz _).resolve_left hne
  · rw [quotMilnorKTwoMk_two_milnorSymbolTwo_of_isRealClosed]
    split_ifs
    rw [map_zero, map_zero]

end RealClosedBijectivity

/-! ### Concrete $p$-Adic and Archimedean Witnesses & Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Concrete $p$-Adic Witness (Arbitrary Prime $q$)**: over $\mathbb{Q}_q$ (`Padic q`) for every
prime $q$, the quadratic Milnor--Galois symbol
$h_{\mathbb{Q}_q, 2} : K_2^{\mathrm{M}}(\mathbb{Q}_q) / 2 K_2^{\mathrm{M}}(\mathbb{Q}_q) \to
H^2(G_{\mathbb{Q}_q}, \mu_2)$ is surjective. -/
theorem cyclotomicMilnorCupModHom_padic_two_surjective (q : ℕ) [Fact q.Prime] :
    Function.Surjective (cyclotomicMilnorCupModHom (-1 : ℚ_[q]) isPrimitiveRoot_neg_one_two) :=
  cyclotomicMilnorCupModHom_two_surjective ℚ_[q]

/-- **Concrete Dyadic Witness ($q = 2$)**: over the $2$-adic field $\mathbb{Q}_2$, the quadratic
Milnor--Galois symbol
$h_{\mathbb{Q}_2, 2} : K_2^{\mathrm{M}}(\mathbb{Q}_2) / 2 K_2^{\mathrm{M}}(\mathbb{Q}_2) \to
H^2(G_{\mathbb{Q}_2}, \mu_2)$ is unconditionally surjective. -/
theorem cyclotomicMilnorCupModHom_padicTwo_surjective :
    Function.Surjective (cyclotomicMilnorCupModHom (-1 : ℚ_[2]) isPrimitiveRoot_neg_one_two) :=
  cyclotomicMilnorCupModHom_padic_two_surjective 2

/-- Over $\mathbb{Q}_2$, the normalized Brauer-invariant local symbol homomorphism
`localMilnorInvariantHom (-1 : ℚ_[2]) isPrimitiveRoot_neg_one_two` onto $\mathbb{Z}/2\mathbb{Z}$ is
surjective. -/
theorem localMilnorInvariantHom_padicTwo_surjective :
    Function.Surjective (localMilnorInvariantHom (-1 : ℚ_[2]) isPrimitiveRoot_neg_one_two) :=
  localMilnorInvariantHom_surjective (p := 2) (n := 1) (-1 : ℚ_[2]) isPrimitiveRoot_neg_one_two

/-- Nonvanishing witness on $\mathbb{Q}_2$: there exists a mod-$2$ Milnor $K_2$-class mapping to a
nonzero Galois cohomology class in $H^2(G_{\mathbb{Q}_2}, \mu_2)$. -/
theorem exists_cyclotomicMilnorCupModHom_padicTwo_ne_zero :
    ∃ x : QuotSMulTop (2 : ℤ) (MilnorKGroup ℚ_[2] 2),
      cyclotomicMilnorCupModHom (-1 : ℚ_[2]) isPrimitiveRoot_neg_one_two x ≠ 0 := by
  obtain ⟨x, hx⟩ := localMilnorInvariantHom_padicTwo_surjective (1 : ZMod 2)
  refine ⟨x, fun h0 ↦ ?_⟩
  rw [localMilnorInvariantHom_apply, h0, map_zero] at hx
  exact one_ne_zero hx.symm

/-- **Concrete Archimedean Witness ($\mathbb{R}$)**: the mod-$2$ Milnor $K_2$-group
$K_2^{\mathrm{M}}(\mathbb{R}) / 2 K_2^{\mathrm{M}}(\mathbb{R})$ has exact cardinality $2$. -/
theorem natCard_quotSMulTop_two_milnorK2_real :
    Nat.card (QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)) = 2 :=
  natCard_quotSMulTop_two_milnorK2_of_isRealClosed ℝ

/-- Over $\mathbb{R}$, the mod-$2$ Milnor symbol $[\{-1, -1\}]$ is nonzero in
$K_2^{\mathrm{M}}(\mathbb{R}) / 2 K_2^{\mathrm{M}}(\mathbb{R})$. -/
theorem quotMilnorKTwoMk_two_neg_one_ne_zero_real :
    quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ (-1) (-1)) ≠ 0 := by
  intro h0
  have h1 := realClosedHilbertModHom_neg_one_symbol ℝ
  rw [h0, map_zero] at h1
  exact one_ne_zero h1.symm

/-- Nonvanishing witness for `cyclotomicMilnorCupModEquivReal` on $[\{-1, -1\}]$. -/
theorem cyclotomicMilnorCupModEquivReal_neg_one_ne_zero :
    cyclotomicMilnorCupModEquivReal (quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ (-1) (-1))) ≠ 0 :=
  cyclotomicMilnorCupModHom_neg_one_ne_zero_real

/-- Over any field $F$ in which every unit is an $m$-th power (`powerSubgroup Fˣ m = ⊤`), the
quotient $K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$ is trivial (`Subsingleton`). -/
theorem subsingleton_quotSMulTop_milnorK2_of_powerSubgroup_eq_top
    {F : Type*} [Field F] {m : ℕ} (htop : powerSubgroup Fˣ m = ⊤) :
    Subsingleton (QuotSMulTop (m : ℤ) (MilnorKGroup F 2)) := by
  have hzero : quotMilnorKTwoMk F m = 0 := by
    refine milnorKTwo_hom_ext fun a b ↦ ?_
    rw [AddMonoidHom.zero_apply]
    have ha : a ∈ powerSubgroup Fˣ m := by
      rw [htop]
      exact Subgroup.mem_top a
    exact quotMilnorKTwoMk_eq_zero_of_mem_powerSubgroup_left ha b
  refine Subsingleton.intro fun p q ↦ ?_
  obtain ⟨x, rfl⟩ := quotMilnorKTwoMk_surjective F m p
  obtain ⟨y, rfl⟩ := quotMilnorKTwoMk_surjective F m q
  rw [DFunLike.congr_fun hzero x, DFunLike.congr_fun hzero y]
  rfl

/-- **Algebraically Closed Divisibility Collapse**: over any algebraically closed field $F$ and
nonzero $m \in \mathbb{N}$, $K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$ is a subsingleton. -/
theorem subsingleton_quotSMulTop_milnorK2_of_isAlgClosed
    (F : Type*) [Field F] [IsAlgClosed F] {m : ℕ} (hm : m ≠ 0) :
    Subsingleton (QuotSMulTop (m : ℤ) (MilnorKGroup F 2)) := by
  refine subsingleton_quotSMulTop_milnorK2_of_powerSubgroup_eq_top ?_
  rw [eq_top_iff]
  intro a _
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : F) (Nat.pos_of_ne_zero hm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hc
    exact a.ne_zero hc.symm
  exact (mem_powerSubgroup_iff _).mpr ⟨Units.mk0 c hc0, Units.ext (by simpa using hc)⟩

/-- **Complex Sharpness Counterexample**: over $\mathbb{C}$, every unit is a square, so
$K_2^{\mathrm{M}}(\mathbb{C}) / 2 K_2^{\mathrm{M}}(\mathbb{C})$ collapses to a subsingleton,
contrasting with `#(K_2^M(ℝ) / 2) = 2`. -/
theorem subsingleton_quotSMulTop_two_milnorK2_complex :
    Subsingleton (QuotSMulTop (2 : ℤ) (MilnorKGroup ℂ 2)) :=
  subsingleton_quotSMulTop_milnorK2_of_isAlgClosed ℂ two_ne_zero

/-- Over $\mathbb{C}$, the mod-$2$ Milnor $K_2$-quotient has cardinality $1$. -/
theorem natCard_quotSMulTop_two_milnorK2_complex :
    Nat.card (QuotSMulTop (2 : ℤ) (MilnorKGroup ℂ 2)) = 1 := by
  let _ : Subsingleton (QuotSMulTop (2 : ℤ) (MilnorKGroup ℂ 2)) :=
    subsingleton_quotSMulTop_two_milnorK2_complex
  exact Nat.card_unique

/-- Over any real closed field $R$ and odd $m \in \mathbb{N}$, every unit of $R$ is an $m$-th power
in $R^\times$: `powerSubgroup Rˣ m = ⊤`. -/
theorem powerSubgroup_eq_top_realClosed_of_odd
    (R : Type*) [Field R] [IsRealClosed R] {m : ℕ} (hm : Odd m) :
    powerSubgroup Rˣ m = ⊤ := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  rw [eq_top_iff]
  intro a _
  obtain ⟨c, hc⟩ := IsRealClosed.exists_eq_pow_of_odd (a : R) hm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0] at hc
    exact a.ne_zero hc
  exact (mem_powerSubgroup_iff _).mpr ⟨Units.mk0 c hc0, Units.ext (by simpa using hc.symm)⟩

/-- **Odd-Exponent Real Closed Sharpness Counterexample**: over any real closed field $R$ and odd
$m \in \mathbb{N}$, $K_2^{\mathrm{M}}(R) / m K_2^{\mathrm{M}}(R)$ is a subsingleton, showing that
evenness of the exponent $2$ in `realClosedHilbertModEquiv` is indispensable. -/
theorem subsingleton_quotSMulTop_milnorK2_realClosed_of_odd
    (R : Type*) [Field R] [IsRealClosed R] {m : ℕ} (hm : Odd m) :
    Subsingleton (QuotSMulTop (m : ℤ) (MilnorKGroup R 2)) :=
  subsingleton_quotSMulTop_milnorK2_of_powerSubgroup_eq_top
    (powerSubgroup_eq_top_realClosed_of_odd R hm)

/-- Specialization of `subsingleton_quotSMulTop_milnorK2_realClosed_of_odd` to $\mathbb{R}$: for
every odd $m \in \mathbb{N}$, $K_2^{\mathrm{M}}(\mathbb{R}) / m K_2^{\mathrm{M}}(\mathbb{R})$ is a
subsingleton. -/
theorem subsingleton_quotSMulTop_milnorK2_real_of_odd {m : ℕ} (hm : Odd m) :
    Subsingleton (QuotSMulTop (m : ℤ) (MilnorKGroup ℝ 2)) :=
  subsingleton_quotSMulTop_milnorK2_realClosed_of_odd ℝ hm

/-- For every odd $m \in \mathbb{N}$, the quotient
$K_2^{\mathrm{M}}(\mathbb{R}) / m K_2^{\mathrm{M}}(\mathbb{R})$ has cardinality $1$. -/
theorem natCard_quotSMulTop_milnorK2_real_of_odd {m : ℕ} (hm : Odd m) :
    Nat.card (QuotSMulTop (m : ℤ) (MilnorKGroup ℝ 2)) = 1 := by
  let _ : Subsingleton (QuotSMulTop (m : ℤ) (MilnorKGroup ℝ 2)) :=
    subsingleton_quotSMulTop_milnorK2_real_of_odd hm
  exact Nat.card_unique

end WitnessesAndSharpness

end PaperLib.TateGaloisSymbol.LocalImage
