module

public import PaperLib.NumberTheory.KTheory.HilbertNormSymbol.HilbertSymbolSynthesis
public import PaperLib.NumberTheory.KTheory.MooreReciprocityKernel.QuadraticProductLaw
public import PaperLib.NumberTheory.KTheory.MooreReciprocityKernel.RationalLocalSymbol
public import PaperLib.NumberTheory.KTheory.MooreReciprocityKernel.TatePrimeFilter

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Tate's Computation of $K_2(\mathbb{Q})$, Moore's Reciprocity Exactness, and Gauss's Law

Following J. Milnor (*Introduction to Algebraic K-Theory*, Annals of Mathematics Studies, No. 72,
Princeton University Press, 1971, §11, Theorem 11.6 and Tate's Appendix) and C. C. Moore (*Group
extensions of p-adic and adelic linear groups*, *Publications Mathématiques de l'IHÉS* **35**,
1968, 5–70, §7, Theorem 7.4), this module synthesizes Tate's Euclidean prime filtration of
$K_2^{\mathrm{M}}(\mathbb{Q})$ with the local quadratic Hilbert symbols across all completions of
$\mathbb{Q}$ to establish the global Moore reciprocity exact sequence, Moore's uniqueness theorem
for the wild dyadic symbol, and Tate's algebraic $K_2(\mathbb{Q})$ deduction of Gauss's law of
quadratic reciprocity:

1. **Non-complex rational places and Moore's localization / product maps
   (`\label{def:moore-maps}`, `\label{prop:moore-norm-residue-bridge}`)**: constructs the indexing
   type `RatNoncomplexPlace` of all non-complex places of $\mathbb{Q}$ ($\infty$, $2$, and odd
   primes $p \neq 2$), the restricted sign direct sum `RatIdelicSignGroup`, the additive local
   Hilbert homomorphisms bridged to `TatePrimeFilter` and to the four-regime local norm residue
   symbols of `HilbertNormSymbol`, the Moore localization homomorphism `mooreLocalizationHom`, and
   the global sign-product map `mooreGlobalProductHom`.
2. **Moore's exact reciprocity sequence over $\mathbb{Q}$ (`\label{thm:moore-exactness}`)**:
   proves $\Pi_{\mathbb{Q}} \circ \mathrm{loc} = 0$, surjectivity of $\Pi_{\mathbb{Q}}$, exactness
   $\mathrm{im}(\mathrm{loc}) = \ker(\Pi_{\mathbb{Q}})$ (`Function.Exact`), the cokernel
   isomorphism $\mathcal{J}_2(\mathbb{Q}) / \mathrm{im}(\mathrm{loc}) \simeq_+
   \mathrm{Additive}(\mathbb{Z}^\times)$, the square-residue characterization of
   $\ker(\mathrm{loc})$, and the non-trivial $4$-torsion witness $2 \cdot \{2, 5\} \in
   \ker(\mathrm{loc}) \setminus \{0\}$.
3. **Moore uniqueness and Tate's $K_2(\mathbb{Q})$ quadratic reciprocity proof
   (`\label{thm:moore-uniqueness-tate-k2}`)**: proves both pointwise uniqueness
   (`moore_uniqueness_dyadicSymbol`) and generator-level Steinberg-symbol uniqueness
   (`moore_uniqueness_dyadicSteinbergSymbol`) of the wild dyadic symbol $(-,-)_2$, constructs Tate's
   intrinsic Steinberg symbol `tateAlgebraicDyadicSymbol` directly from
   `TatePrimeFilter.milnorK2RatHom` and Euler's sign homomorphism, identifies it with
   `ratDyadicHilbert`, and recovers Gauss's quadratic reciprocity law
   $(p/q)(q/p) = (-1)^{((p-1)/2)((q-1)/2)}$.

## Main declarations

- `NumberTheory.KTheory.MooreReciprocityKernel.RatNoncomplexPlace`,
  `NumberTheory.KTheory.MooreReciprocityKernel.RatIdelicSignGroup`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreLocalizationHom`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreGlobalProductHom`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreLocalizationHom_real_eq_normResidueSymbol`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreLocalizationHom_dyadic_eq_normResidueSymbol`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreLocalizationHom_oddPrime_eq_normResidueSymbol`.
- `NumberTheory.KTheory.MooreReciprocityKernel.mooreGlobalProductHom_comp_mooreLocalizationHom`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreGlobalProductHom_surjective`,
  `NumberTheory.KTheory.MooreReciprocityKernel.range_mooreLocalizationHom_eq_ker`,
  `NumberTheory.KTheory.MooreReciprocityKernel.exact_mooreLocalization_mooreGlobalProduct`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mooreReciprocityCokernelEquiv`,
  `NumberTheory.KTheory.MooreReciprocityKernel.mem_ker_mooreLocalizationHom_iff`,
  `NumberTheory.KTheory.MooreReciprocityKernel.two_nsmul_symbol₂_two_five_mem_ker_and_ne_zero`.
- `NumberTheory.KTheory.MooreReciprocityKernel.moore_uniqueness_dyadicSymbol`,
  `NumberTheory.KTheory.MooreReciprocityKernel.moore_uniqueness_dyadicSteinbergSymbol`,
  `NumberTheory.KTheory.MooreReciprocityKernel.tateAlgebraicDyadicK2Hom`,
  `NumberTheory.KTheory.MooreReciprocityKernel.tateAlgebraicDyadicSymbol`,
  `NumberTheory.KTheory.MooreReciprocityKernel.tateAlgebraicDyadicSymbol_eq_ratDyadicHilbert`,
  `NumberTheory.KTheory.MooreReciprocityKernel.quadraticReciprocity_from_tateK2`.
-/

@[expose] public section

open scoped DirectSum

namespace NumberTheory.KTheory.MooreReciprocityKernel

open MilnorKTheory
open NumberTheory.KTheory.RationalLocalSymbol
open NumberTheory.KTheory.QuadraticProductLaw

/-! ### 1. Elementary Sign Helpers and $K_2^{\mathrm{M}}(\mathbb{Q})$ Extensionality -/

private theorem intUnits_inv_eq_self (ε : ℤˣ) : ε⁻¹ = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · decide

private theorem intUnits_mul_self (ε : ℤˣ) : ε * ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · decide

private theorem two_nsmul_additive_intUnits (s : Additive ℤˣ) : (2 : ℕ) • s = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero, sq]
  exact intUnits_mul_self (Additive.toMul s)

private theorem milnorK2_addHom_ext {M : Type*} [AddCommGroup M]
    {f g : MilnorKGroup ℚ 2 →+ M}
    (h : ∀ a b : ℚˣ, f (symbol₂ a b) = g (symbol₂ a b)) : f = g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have hmem : x ∈ AddSubgroup.closure (Set.range fun uv : ℚˣ × ℚˣ ↦ symbol₂ uv.1 uv.2) := by
    rw [MilnorKTheory.span_symbol₂_eq_top]
    trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hy
    exact h a b
  | zero => simp
  | add _ _ _ _ ihy ihz => rw [map_add, map_add, ihy, ihz]
  | neg _ _ ihy => rw [map_neg, map_neg, ihy]

private theorem directSum_finset_sum_apply {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommGroup (β i)] {α : Type*} (s : Finset α) (f : α → ⨁ i, β i) (j : ι) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f a j + (∑ x ∈ s, f x) j = f a j + ∑ x ∈ s, f x j
    rw [ih]

/-! ### 2. Non-Complex Places of $\mathbb{Q}$ and the Moore Localization Homomorphism -/

/-- The non-complex places of $\mathbb{Q}$ (`\label{def:moore-maps}`): the real archimedean place
$\infty$, the dyadic place $2$, and the odd rational primes $p \neq 2$. -/
inductive RatNoncomplexPlace : Type
  /-- The archimedean completion $\mathbb{Q}_\infty = \mathbb{R}$. -/
  | real : RatNoncomplexPlace
  /-- The wild dyadic completion $\mathbb{Q}_2$. -/
  | dyadic : RatNoncomplexPlace
  /-- The tamely ramified odd-$p$ completion $\mathbb{Q}_p$ ($p \neq 2$). -/
  | oddPrime (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) : RatNoncomplexPlace
  deriving DecidableEq

instance instInhabitedRatNoncomplexPlace : Inhabited RatNoncomplexPlace := ⟨.real⟩

/-- Distinctness of the real and dyadic places in `RatNoncomplexPlace`. -/
theorem RatNoncomplexPlace.real_ne_dyadic :
    RatNoncomplexPlace.real ≠ RatNoncomplexPlace.dyadic := by
  decide

/-- Injectivity of `RatNoncomplexPlace.oddPrime`. -/
theorem RatNoncomplexPlace.oddPrime_injective :
    Function.Injective RatNoncomplexPlace.oddPrime := fun _ _ h ↦ by
  injection h

/-- The restricted direct sum
$\mathcal{J}_2(\mathbb{Q}) = \bigoplus_{v \in \mathcal{V}_{\mathbb{Q}}}
\mathrm{Additive}(\mathbb{Z}^\times)$ of local quadratic sign groups across all non-complex places
of $\mathbb{Q}$ (`\label{def:moore-maps}`). -/
abbrev RatIdelicSignGroup : Type :=
  ⨁ (_ : RatNoncomplexPlace), Additive ℤˣ

/-- Explicit unfolding of `RatIdelicSignGroup` (`\label{def:moore-maps}`). -/
theorem RatIdelicSignGroup_def :
    RatIdelicSignGroup = (⨁ (_ : RatNoncomplexPlace), Additive ℤˣ) := rfl

/-- Additive real Hilbert homomorphism $K_2^{\mathrm{M}}(\mathbb{Q}) \to_+
\mathrm{Additive}(\mathbb{Z}^\times)$ (`\label{def:moore-maps}`). -/
noncomputable def ratRealAddHom : MilnorKGroup ℚ 2 →+ Additive ℤˣ where
  toFun x := Additive.ofMul (ratRealHilbertK2Hom (Multiplicative.ofAdd x))
  map_zero' := by rw [ofAdd_zero, map_one, ofMul_one]
  map_add' x y := by rw [ofAdd_add, map_mul, ofMul_mul]

/-- Explicit unfolding of `ratRealAddHom`. -/
theorem ratRealAddHom_def (x : MilnorKGroup ℚ 2) :
    ratRealAddHom x = Additive.ofMul (ratRealHilbertK2Hom (Multiplicative.ofAdd x)) := rfl

/-- Evaluation of `ratRealAddHom` on a pure symbol $\{a, b\}$. -/
@[simp] theorem ratRealAddHom_symbol₂ (a b : ℚˣ) :
    ratRealAddHom (symbol₂ a b) = Additive.ofMul (ratRealHilbert a b) := by
  rw [ratRealAddHom_def, ratRealHilbertK2Hom_ofAdd_symbol₂]

/-- Agreement between `ratRealAddHom` and `TatePrimeFilter.ratArchimedeanAddHom`. -/
theorem ratRealAddHom_eq_ratArchimedeanAddHom :
    ratRealAddHom = TatePrimeFilter.ratArchimedeanAddHom := by
  refine milnorK2_addHom_ext fun a b ↦ ?_
  rw [ratRealAddHom_symbol₂, TatePrimeFilter.ratArchimedeanAddHom_symbol₂,
    ratRealHilbert_eq_hilbertSymbol_real, TatePrimeFilter.ratRealHilbertSymbol_def]

/-- Additive dyadic Hilbert homomorphism $K_2^{\mathrm{M}}(\mathbb{Q}) \to_+
\mathrm{Additive}(\mathbb{Z}^\times)$ (`\label{def:moore-maps}`). -/
noncomputable def ratDyadicAddHom : MilnorKGroup ℚ 2 →+ Additive ℤˣ where
  toFun x := Additive.ofMul (ratDyadicHilbertK2Hom (Multiplicative.ofAdd x))
  map_zero' := by rw [ofAdd_zero, map_one, ofMul_one]
  map_add' x y := by rw [ofAdd_add, map_mul, ofMul_mul]

/-- Explicit unfolding of `ratDyadicAddHom`. -/
theorem ratDyadicAddHom_def (x : MilnorKGroup ℚ 2) :
    ratDyadicAddHom x = Additive.ofMul (ratDyadicHilbertK2Hom (Multiplicative.ofAdd x)) := rfl

/-- Evaluation of `ratDyadicAddHom` on a pure symbol $\{a, b\}$. -/
@[simp] theorem ratDyadicAddHom_symbol₂ (a b : ℚˣ) :
    ratDyadicAddHom (symbol₂ a b) = Additive.ofMul (ratDyadicHilbert a b) := by
  rw [ratDyadicAddHom_def, ratDyadicHilbertK2Hom_ofAdd_symbol₂]

/-- Additive Euler $(p - 1)/2$-power sign homomorphism
$\mathrm{Additive}((\mathbb{Z}/p\mathbb{Z})^\times) \to_+ \mathrm{Additive}(\mathbb{Z}^\times)$ at
an odd prime $p \neq 2$ (`\label{def:moore-maps}`). -/
noncomputable def oddEulerAddHom (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    Additive (ZMod p.1)ˣ →+ Additive ℤˣ where
  toFun u := Additive.ofMul (@oddEulerSignHom p.1 ⟨p.2.1⟩ p.2.2 (Additive.toMul u))
  map_zero' := by
    have : Fact p.1.Prime := ⟨p.2.1⟩
    rw [toMul_zero, map_one, ofMul_one]
  map_add' u v := by
    have : Fact p.1.Prime := ⟨p.2.1⟩
    rw [toMul_add, map_mul, ofMul_mul]

/-- Explicit unfolding of `oddEulerAddHom`. -/
theorem oddEulerAddHom_def (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) (u : Additive (ZMod p.1)ˣ) :
    oddEulerAddHom p u =
      Additive.ofMul (@oddEulerSignHom p.1 ⟨p.2.1⟩ p.2.2 (Additive.toMul u)) := rfl

/-- Evaluation of `oddEulerAddHom` on `Additive.ofMul w`. -/
@[simp] theorem oddEulerAddHom_ofMul (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) (w : (ZMod p.1)ˣ) :
    oddEulerAddHom p (Additive.ofMul w) =
      Additive.ofMul (@oddEulerSignHom p.1 ⟨p.2.1⟩ p.2.2 w) := by
  rw [oddEulerAddHom_def, toMul_ofMul]

/-- Surjectivity of `oddEulerAddHom p` onto $\mathrm{Additive}(\mathbb{Z}^\times)$ at every odd
prime $p \neq 2$. -/
theorem oddEulerAddHom_surjective (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    Function.Surjective (oddEulerAddHom p) := fun s ↦ by
  have : Fact p.1.Prime := ⟨p.2.1⟩
  rcases Int.units_eq_one_or (Additive.toMul s) with h1 | hm1
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact Additive.toMul.injective (toMul_zero.trans h1.symm)
  · have hchar : ringChar (ZMod p.1) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact p.2.2
    obtain ⟨w, hw⟩ := quadraticChar_exists_neg_one' hchar
    refine ⟨Additive.ofMul w, ?_⟩
    rw [oddEulerAddHom_ofMul]
    apply Additive.toMul.injective
    rw [toMul_ofMul, hm1]
    apply Units.ext
    rw [oddEulerSignHom_eq_quadraticChar, MulChar.coe_toUnitHom, hw, Units.val_neg, Units.val_one]

/-- Kernel characterization of `oddEulerAddHom p`: $u \in \ker(\chi_p)$ iff $u$ is a square in
$(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem oddEulerAddHom_eq_zero_iff_isSquare (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2})
    (u : Additive (ZMod p.1)ˣ) :
    oddEulerAddHom p u = 0 ↔ IsSquare (Additive.toMul u) := by
  have : Fact p.1.Prime := ⟨p.2.1⟩
  rw [oddEulerAddHom_def, ofMul_eq_zero, oddEulerSignHom_eq_quadraticChar, Units.ext_iff,
    MulChar.coe_toUnitHom, Units.val_one,
    quadraticChar_one_iff_isSquare (Additive.toMul u).ne_zero]
  constructor
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := fun h0 ↦ (Additive.toMul u).ne_zero (by rw [hz, h0, mul_zero])
    exact ⟨Units.mk0 z hz0, Units.ext hz⟩
  · rintro ⟨c, hc⟩
    exact ⟨(c : ZMod p.1), by rw [hc, Units.val_mul]⟩

/-- Additive odd-$p$ Hilbert homomorphism $K_2^{\mathrm{M}}(\mathbb{Q}) \to_+
\mathrm{Additive}(\mathbb{Z}^\times)$ (`\label{def:moore-maps}`). -/
noncomputable def ratOddAddHom (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    MilnorKGroup ℚ 2 →+ Additive ℤˣ where
  toFun x := Additive.ofMul (@ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2 (Multiplicative.ofAdd x))
  map_zero' := by
    have : Fact p.1.Prime := ⟨p.2.1⟩
    rw [ofAdd_zero, map_one, ofMul_one]
  map_add' x y := by
    have : Fact p.1.Prime := ⟨p.2.1⟩
    rw [ofAdd_add, map_mul, ofMul_mul]

/-- Explicit unfolding of `ratOddAddHom`. -/
theorem ratOddAddHom_def (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) (x : MilnorKGroup ℚ 2) :
    ratOddAddHom p x =
      Additive.ofMul (@ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2 (Multiplicative.ofAdd x)) := rfl

/-- Evaluation of `ratOddAddHom p` on a pure symbol $\{a, b\}$. -/
@[simp] theorem ratOddAddHom_symbol₂ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) (a b : ℚˣ) :
    ratOddAddHom p (symbol₂ a b) = Additive.ofMul (@ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) := by
  have : Fact p.1.Prime := ⟨p.2.1⟩
  rw [ratOddAddHom_def, ratOddHilbertK2Hom_ofAdd_symbol₂]

private theorem padicResidueEquiv_eq_residueField (p : ℕ) [Fact p.Prime] :
    (TatePrimeFilter.padicResidueEquiv p : IsLocalRing.ResidueField ℤ_[p] →* ZMod p) =
      (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p) := by
  ext q
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective q
  change TatePrimeFilter.padicResidueEquiv p (IsLocalRing.residue ℤ_[p] x) =
    PadicInt.residueField (IsLocalRing.residue ℤ_[p] x)
  rw [TatePrimeFilter.padicResidueEquiv_residue]
  exact congrFun (congrArg DFunLike.coe (PadicInt.toZMod_eq_residueField_comp_residue (p := p))) x

private theorem ratTameAddHom_symbol₂_eq_ratTameSymbol (p : ℕ) [Fact p.Prime] (a b : ℚˣ) :
    TatePrimeFilter.ratTameAddHom p (symbol₂ a b) = Additive.ofMul (ratTameSymbol p a b) := by
  rw [TatePrimeFilter.ratTameAddHom_symbol₂, ratTameSymbol_def, padicResidueEquiv_eq_residueField]
  have hu (u : ℚˣ) :
      Units.map (Rat.castHom ℚ_[p] : ℚ →* ℚ_[p]) u =
        Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom u :=
    Units.ext (by simp [eq_ratCast])
  rw [hu a, hu b]

/-- Factorization of `ratOddAddHom p` as `oddEulerAddHom p` composed with
`TatePrimeFilter.ratTameAddHom p`. -/
theorem ratOddAddHom_eq_comp_ratTameAddHom (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    ratOddAddHom p = (oddEulerAddHom p).comp (@TatePrimeFilter.ratTameAddHom p.1 ⟨p.2.1⟩) := by
  have : Fact p.1.Prime := ⟨p.2.1⟩
  refine milnorK2_addHom_ext fun a b ↦ ?_
  rw [ratOddAddHom_symbol₂, AddMonoidHom.comp_apply, ratTameAddHom_symbol₂_eq_ratTameSymbol,
    oddEulerAddHom_ofMul, ratOddHilbert_def]

/-- Direct-sum embedding of odd-prime tame residues into `RatIdelicSignGroup` via Euler's sign
homomorphisms (`\label{def:moore-maps}`). -/
noncomputable def oddEulerIdelicHom :
    (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ) →+ RatIdelicSignGroup :=
  DirectSum.toAddMonoid fun p ↦
    (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) (.oddPrime p)).comp (oddEulerAddHom p)

/-- Explicit unfolding of `oddEulerIdelicHom`. -/
theorem oddEulerIdelicHom_def :
    oddEulerIdelicHom = DirectSum.toAddMonoid (fun p ↦
      (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) (.oddPrime p)).comp
        (oddEulerAddHom p)) := rfl

private theorem oddEulerIdelicHom_real
    (d : ⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ) :
    oddEulerIdelicHom d .real = 0 := by
  induction d using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    rfl
  | of p u =>
    rw [oddEulerIdelicHom_def, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    exact DirectSum.of_eq_of_ne (RatNoncomplexPlace.oddPrime p) RatNoncomplexPlace.real _
      (fun h ↦ by cases h)
  | add d₁ d₂ ih₁ ih₂ =>
    rw [map_add]
    change oddEulerIdelicHom d₁ .real + oddEulerIdelicHom d₂ .real = 0
    rw [ih₁, ih₂, add_zero]

private theorem oddEulerIdelicHom_dyadic
    (d : ⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ) :
    oddEulerIdelicHom d .dyadic = 0 := by
  induction d using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    rfl
  | of p u =>
    rw [oddEulerIdelicHom_def, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    exact DirectSum.of_eq_of_ne (RatNoncomplexPlace.oddPrime p) RatNoncomplexPlace.dyadic _
      (fun h ↦ by cases h)
  | add d₁ d₂ ih₁ ih₂ =>
    rw [map_add]
    change oddEulerIdelicHom d₁ .dyadic + oddEulerIdelicHom d₂ .dyadic = 0
    rw [ih₁, ih₂, add_zero]

private theorem oddEulerIdelicHom_oddPrime
    (d : ⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ)
    (q : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    oddEulerIdelicHom d (.oddPrime q) = oddEulerAddHom q (d q) := by
  induction d using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    change (0 : Additive ℤˣ) = oddEulerAddHom q 0
    rw [map_zero]
  | of p u =>
    rw [oddEulerIdelicHom_def, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · have hne : RatNoncomplexPlace.oddPrime q ≠ RatNoncomplexPlace.oddPrime p :=
        fun h ↦ hpq (RatNoncomplexPlace.oddPrime_injective h).symm
      have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) (.oddPrime p)
          (oddEulerAddHom p u)) (.oddPrime q) = 0 :=
        DirectSum.of_eq_of_ne _ _ _ hne
      have h2 : (DirectSum.of (fun r : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ Additive (ZMod r.1)ˣ) p u)
          q = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpq)
      rw [h1, h2, map_zero]
  | add d₁ d₂ ih₁ ih₂ =>
    rw [map_add]
    change oddEulerIdelicHom d₁ (.oddPrime q) + oddEulerIdelicHom d₂ (.oddPrime q) =
      oddEulerAddHom q (d₁ q + d₂ q)
    rw [ih₁, ih₂, map_add]

/-- **Moore's localization homomorphism**
$\mathrm{loc} : K_2^{\mathrm{M}}(\mathbb{Q}) \to_+ \mathcal{J}_2(\mathbb{Q})$ sending a class
$x \in K_2^{\mathrm{M}}(\mathbb{Q})$ to its finitely supported family of real, dyadic, and odd-$p$
quadratic Hilbert signs (`\label{def:moore-maps}`). -/
noncomputable def mooreLocalizationHom : MilnorKGroup ℚ 2 →+ RatIdelicSignGroup :=
  ((DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real).comp ratRealAddHom) +
    ((DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic).comp ratDyadicAddHom) +
    oddEulerIdelicHom.comp TatePrimeFilter.oddTameDirectSumHom

/-- Explicit unfolding of `mooreLocalizationHom` (`\label{def:moore-maps}`). -/
theorem mooreLocalizationHom_def (x : MilnorKGroup ℚ 2) :
    mooreLocalizationHom x =
      DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real (ratRealAddHom x) +
        DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic (ratDyadicAddHom x) +
        oddEulerIdelicHom (TatePrimeFilter.oddTameDirectSumHom x) := rfl

/-- Real coordinate of `mooreLocalizationHom x`. -/
@[simp] theorem mooreLocalizationHom_real (x : MilnorKGroup ℚ 2) :
    mooreLocalizationHom x .real = ratRealAddHom x := by
  rw [mooreLocalizationHom_def]
  change (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real (ratRealAddHom x)) .real +
    (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic (ratDyadicAddHom x)) .real +
    oddEulerIdelicHom (TatePrimeFilter.oddTameDirectSumHom x) .real = ratRealAddHom x
  have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real
      (ratRealAddHom x)) .real = ratRealAddHom x := DirectSum.of_eq_same _ _
  have h2 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic
      (ratDyadicAddHom x)) .real = 0 := DirectSum.of_eq_of_ne _ _ _ (by decide)
  rw [h1, h2, oddEulerIdelicHom_real, add_zero, add_zero]

/-- Dyadic coordinate of `mooreLocalizationHom x`. -/
@[simp] theorem mooreLocalizationHom_dyadic (x : MilnorKGroup ℚ 2) :
    mooreLocalizationHom x .dyadic = ratDyadicAddHom x := by
  rw [mooreLocalizationHom_def]
  change (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real
      (ratRealAddHom x)) .dyadic +
    (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic
      (ratDyadicAddHom x)) .dyadic +
    oddEulerIdelicHom (TatePrimeFilter.oddTameDirectSumHom x) .dyadic = ratDyadicAddHom x
  have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real
      (ratRealAddHom x)) .dyadic = 0 := DirectSum.of_eq_of_ne _ _ _ (by decide)
  have h2 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic
      (ratDyadicAddHom x)) .dyadic = ratDyadicAddHom x := DirectSum.of_eq_same _ _
  rw [h1, h2, oddEulerIdelicHom_dyadic, zero_add, add_zero]

/-- Odd-prime coordinate of `mooreLocalizationHom x` at $p \neq 2$. -/
@[simp] theorem mooreLocalizationHom_oddPrime (x : MilnorKGroup ℚ 2)
    (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    mooreLocalizationHom x (.oddPrime p) = ratOddAddHom p x := by
  rw [mooreLocalizationHom_def]
  change (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real
      (ratRealAddHom x)) (.oddPrime p) +
    (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic
      (ratDyadicAddHom x)) (.oddPrime p) +
    oddEulerIdelicHom (TatePrimeFilter.oddTameDirectSumHom x) (.oddPrime p) = ratOddAddHom p x
  have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real
      (ratRealAddHom x)) (.oddPrime p) = 0 :=
    DirectSum.of_eq_of_ne _ _ _ (fun h ↦ by cases h)
  have h2 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic
      (ratDyadicAddHom x)) (.oddPrime p) = 0 :=
    DirectSum.of_eq_of_ne _ _ _ (fun h ↦ by cases h)
  rw [h1, h2, oddEulerIdelicHom_oddPrime, TatePrimeFilter.oddTameDirectSumHom_apply, zero_add,
    zero_add, ratOddAddHom_eq_comp_ratTameAddHom, AddMonoidHom.comp_apply]

/-- **Archimedean completion norm-residue bridge** (`\label{prop:moore-norm-residue-bridge}`):
transporting the `.real` coordinate of `mooreLocalizationHom (symbol₂ a b)` into $\mu_2(\mathbb{R})$
coincides with `HilbertNormSymbol.realNormResidueSymbol` on $\mathbb{R}^\times$. -/
theorem mooreLocalizationHom_real_eq_normResidueSymbol (a b : ℚˣ) :
    NumberTheory.KTheory.DyadicArchimedean.intUnitsEquivRootsOfUnityTwo ℝ
        (Additive.toMul (mooreLocalizationHom (symbol₂ a b) .real)) =
      NumberTheory.KTheory.HilbertNormSymbol.realNormResidueSymbol.symbol
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) a)
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) b) := by
  rw [mooreLocalizationHom_real, ratRealAddHom_symbol₂, toMul_ofMul,
    ratRealHilbert_eq_hilbertSymbol_real,
    NumberTheory.KTheory.HilbertNormSymbol.realNormResidueSymbol_def,
    NumberTheory.KTheory.DyadicArchimedean.realHilbertNormSymbol_def]

/-- **Dyadic completion norm-residue bridge** (`\label{prop:moore-norm-residue-bridge}`):
transporting the `.dyadic` coordinate of `mooreLocalizationHom (symbol₂ a b)` into
$\mu_2(\mathbb{Q}_2)$ coincides with `HilbertNormSymbol.dyadicNormResidueSymbol` on
$\mathbb{Q}_2^\times$. -/
theorem mooreLocalizationHom_dyadic_eq_normResidueSymbol (a b : ℚˣ) :
    NumberTheory.KTheory.DyadicArchimedean.intUnitsEquivRootsOfUnityTwo ℚ_[2]
        (Additive.toMul (mooreLocalizationHom (symbol₂ a b) .dyadic)) =
      NumberTheory.KTheory.HilbertNormSymbol.dyadicNormResidueSymbol.symbol
        (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom b) := by
  rw [mooreLocalizationHom_dyadic, ratDyadicAddHom_symbol₂, toMul_ofMul,
    ratDyadicHilbert_def,
    NumberTheory.KTheory.HilbertNormSymbol.dyadicNormResidueSymbol_def,
    NumberTheory.KTheory.DyadicArchimedean.dyadicHilbertNormSymbol_def]

/-- **Odd-prime completion norm-residue bridge** (`\label{prop:moore-norm-residue-bridge}`):
transporting the `.oddPrime ⟨p, ...⟩` coordinate of `mooreLocalizationHom (symbol₂ a b)` into
$\mu_2(\mathbb{Q}_p)$ coincides with `HilbertNormSymbol.padicNormResidueSymbol p 2` on
$\mathbb{Q}_p^\times$. -/
theorem mooreLocalizationHom_oddPrime_eq_normResidueSymbol
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℚˣ) :
    NumberTheory.KTheory.PadicPowerResidue.intUnitsToRootsOfUnityTwo p
        (Additive.toMul
          (mooreLocalizationHom (symbol₂ a b) (.oddPrime ⟨p, Fact.out, hp⟩))) =
      (NumberTheory.KTheory.HilbertNormSymbol.padicNormResidueSymbol p 2
        (NumberTheory.KTheory.PadicPowerResidue.two_dvd_pred_of_prime_ne_two p hp)).symbol
        (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom b) := by
  rw [mooreLocalizationHom_oddPrime, ratOddAddHom_symbol₂, toMul_ofMul]
  change NumberTheory.KTheory.PadicPowerResidue.intUnitsToRootsOfUnityTwo p
      (ratOddHilbert p hp a b) = _
  rw [ratOddHilbert_eq_hilbertSymbol_padic p hp a b,
    NumberTheory.KTheory.HilbertNormSymbol.padicNormResidueSymbol_two_eq_hilbertSymbol p hp]

/-- **Moore's global reciprocity product homomorphism**
$\Pi_{\mathbb{Q}} : \mathcal{J}_2(\mathbb{Q}) \to_+ \mathrm{Additive}(\mathbb{Z}^\times)$ summing
all local quadratic signs across $\mathcal{V}_{\mathbb{Q}}$ (`\label{def:moore-maps}`). -/
def mooreGlobalProductHom : RatIdelicSignGroup →+ Additive ℤˣ :=
  DirectSum.toAddMonoid fun _ : RatNoncomplexPlace ↦ AddMonoidHom.id (Additive ℤˣ)

/-- Explicit unfolding of `mooreGlobalProductHom` (`\label{def:moore-maps}`). -/
theorem mooreGlobalProductHom_def :
    mooreGlobalProductHom =
      DirectSum.toAddMonoid (fun _ : RatNoncomplexPlace ↦ AddMonoidHom.id (Additive ℤˣ)) := rfl

/-- Evaluation of `mooreGlobalProductHom` on a single-place generator `DirectSum.of _ v s`. -/
@[simp] theorem mooreGlobalProductHom_of (v : RatNoncomplexPlace) (s : Additive ℤˣ) :
    mooreGlobalProductHom
      (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) v s) = s := by
  rw [mooreGlobalProductHom_def, DirectSum.toAddMonoid_of, AddMonoidHom.id_apply]

/-! ### 3. Moore's Exact Reciprocity Sequence over $\mathbb{Q}$ -/

/-- Direct-sum Euler sign homomorphism
$\bigoplus_{p \neq 2} \mathrm{Additive}((\mathbb{Z}/p\mathbb{Z})^\times) \to_+
\mathrm{Additive}(\mathbb{Z}^\times)$. -/
noncomputable def tateOddEulerSumHom :
    (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ) →+ Additive ℤˣ :=
  DirectSum.toAddMonoid oddEulerAddHom

/-- Explicit unfolding of `tateOddEulerSumHom`. -/
theorem tateOddEulerSumHom_def :
    tateOddEulerSumHom = DirectSum.toAddMonoid oddEulerAddHom := rfl

private theorem mooreGlobalProductHom_comp_oddEulerIdelicHom :
    mooreGlobalProductHom.comp oddEulerIdelicHom = tateOddEulerSumHom := by
  refine DirectSum.addHom_ext fun p u ↦ ?_
  rw [AddMonoidHom.comp_apply, oddEulerIdelicHom_def, DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply, mooreGlobalProductHom_of, tateOddEulerSumHom_def,
    DirectSum.toAddMonoid_of]

private theorem tateOddEulerSumHom_symbol₂ (a b : ℚˣ) :
    tateOddEulerSumHom (TatePrimeFilter.oddTameDirectSumHom (symbol₂ a b)) =
      Additive.ofMul
        (∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) := by
  classical
  let N : ℕ := (TatePrimeFilter.exists_mem_tateSubgroup (symbol₂ a b)).choose
  have hN : symbol₂ a b ∈ TatePrimeFilter.tateSubgroup N :=
    (TatePrimeFilter.exists_mem_tateSubgroup (symbol₂ a b)).choose_spec
  have hd_eq : TatePrimeFilter.oddTameDirectSumHom (symbol₂ a b) =
      TatePrimeFilter.oddTameSumAt N (symbol₂ a b) := by
    refine DFinsupp.ext fun p ↦ ?_
    rw [TatePrimeFilter.oddTameDirectSumHom_apply, TatePrimeFilter.oddTameSumAt_def,
      directSum_finset_sum_apply]
    by_cases hpN : p.1 ≤ N
    · symm
      rw [Finset.sum_eq_single p]
      · exact DirectSum.of_eq_same p _
      · intro q _ hqp
        exact DirectSum.of_eq_of_ne q p _ (Ne.symm hqp)
      · intro hnot
        exact absurd (TatePrimeFilter.mem_oddPrimesLe_iff.mpr hpN) hnot
    · symm
      rw [Finset.sum_eq_zero fun q hq ↦ DirectSum.of_eq_of_ne q p _ (fun h ↦
        hpN (h ▸ TatePrimeFilter.mem_oddPrimesLe_iff.mp hq))]
      have : Fact p.1.Prime := ⟨p.2.1⟩
      exact (TatePrimeFilter.ratTameAddHom_eq_zero_of_mem_tateSubgroup_pred p.1
        (TatePrimeFilter.tateSubgroup_mono (by omega) hN)).symm
  have hsupp : Function.mulSupport
      (fun p : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) ⊆
      ↑(TatePrimeFilter.oddPrimesLe N) := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, TatePrimeFilter.mem_oddPrimesLe_iff]
    by_contra hnot
    have : Fact p.1.Prime := ⟨p.2.1⟩
    have ht0 : TatePrimeFilter.ratTameAddHom p.1 (symbol₂ a b) = 0 :=
      TatePrimeFilter.ratTameAddHom_eq_zero_of_mem_tateSubgroup_pred p.1
        (TatePrimeFilter.tateSubgroup_mono (by omega) hN)
    have hodd0 : ratOddAddHom p (symbol₂ a b) = 0 := by
      rw [ratOddAddHom_eq_comp_ratTameAddHom, AddMonoidHom.comp_apply, ht0, map_zero]
    rw [ratOddAddHom_symbol₂, ofMul_eq_zero] at hodd0
    exact hp hodd0
  rw [hd_eq, TatePrimeFilter.oddTameSumAt_def, map_sum,
    finprod_eq_prod_of_mulSupport_subset _ hsupp, ofMul_prod]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tateOddEulerSumHom_def, DirectSum.toAddMonoid_of, ← AddMonoidHom.comp_apply,
    ← ratOddAddHom_eq_comp_ratTameAddHom, ratOddAddHom_symbol₂]

/-- **Reciprocity vanishing** (`\label{thm:moore-exactness}`(i)): the composite
$\Pi_{\mathbb{Q}} \circ \mathrm{loc} : K_2^{\mathrm{M}}(\mathbb{Q}) \to_+
\mathrm{Additive}(\mathbb{Z}^\times)$ is identically zero. -/
theorem mooreGlobalProductHom_comp_mooreLocalizationHom :
    mooreGlobalProductHom.comp mooreLocalizationHom = 0 := by
  refine milnorK2_addHom_ext fun a b ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, mooreLocalizationHom_def, map_add,
    map_add, mooreGlobalProductHom_of, mooreGlobalProductHom_of, ← AddMonoidHom.comp_apply,
    mooreGlobalProductHom_comp_oddEulerIdelicHom, tateOddEulerSumHom_symbol₂,
    ratRealAddHom_symbol₂, ratDyadicAddHom_symbol₂, ← ofMul_mul, ← ofMul_mul,
    hilbertQuadraticProductLaw, ofMul_one]

/-- Pointwise form of reciprocity vanishing: $\Pi_{\mathbb{Q}}(\mathrm{loc}(x)) = 0$ for all
$x \in K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp] theorem mooreGlobalProductHom_mooreLocalizationHom (x : MilnorKGroup ℚ 2) :
    mooreGlobalProductHom (mooreLocalizationHom x) = 0 :=
  DFunLike.congr_fun mooreGlobalProductHom_comp_mooreLocalizationHom x

/-- **Surjectivity of $\Pi_{\mathbb{Q}}$** (`\label{thm:moore-exactness}`(ii)): the global
sign-product homomorphism $\mathcal{J}_2(\mathbb{Q}) \to_+ \mathrm{Additive}(\mathbb{Z}^\times)$ is
surjective. -/
theorem mooreGlobalProductHom_surjective : Function.Surjective mooreGlobalProductHom := fun s ↦
  ⟨DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real s,
    mooreGlobalProductHom_of .real s⟩

private def oddPlaceProjHom :
    RatIdelicSignGroup →+ (⨁ (_ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), Additive ℤˣ) :=
  DirectSum.toAddMonoid fun v ↦
    match v with
    | .real => 0
    | .dyadic => 0
    | .oddPrime p => DirectSum.of (fun _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ Additive ℤˣ) p

private def oddSignIdelicHom :
    (⨁ (_ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), Additive ℤˣ) →+ RatIdelicSignGroup :=
  DirectSum.toAddMonoid fun p ↦
    DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) (.oddPrime p)

private noncomputable def oddEulerDirectSumHom :
    (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ) →+
      (⨁ (_ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), Additive ℤˣ) :=
  DirectSum.toAddMonoid fun p ↦
    (DirectSum.of (fun _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ Additive ℤˣ) p).comp (oddEulerAddHom p)

private theorem oddSignIdelicHom_comp_oddEulerDirectSumHom :
    oddSignIdelicHom.comp oddEulerDirectSumHom = oddEulerIdelicHom := by
  refine DirectSum.addHom_ext fun p u ↦ ?_
  simp [oddEulerDirectSumHom, oddSignIdelicHom, oddEulerIdelicHom_def]

private theorem oddEulerDirectSumHom_surjective :
    Function.Surjective oddEulerDirectSumHom := fun η ↦ by
  induction η using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of p s =>
    obtain ⟨u, hu⟩ := oddEulerAddHom_surjective p s
    refine ⟨DirectSum.of (fun q : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ Additive (ZMod q.1)ˣ) p u, ?_⟩
    simp [oddEulerDirectSumHom, hu]
  | add η₁ η₂ ih₁ ih₂ =>
    obtain ⟨d₁, rfl⟩ := ih₁
    obtain ⟨d₂, rfl⟩ := ih₂
    exact ⟨d₁ + d₂, map_add _ d₁ d₂⟩

private theorem idelic_decomp (ξ : RatIdelicSignGroup) :
    ξ = DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real (ξ .real) +
      DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic (ξ .dyadic) +
      oddSignIdelicHom (oddPlaceProjHom ξ) := by
  induction ξ using DirectSum.induction_on with
  | zero => simp
  | of v s =>
    cases v with
    | real =>
      simp only [oddPlaceProjHom, DirectSum.toAddMonoid_of, AddMonoidHom.zero_apply, map_zero,
        add_zero]
      have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real s) .real = s :=
        DirectSum.of_eq_same _ _
      have h2 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .real s) .dyadic = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (by decide)
      rw [h1, h2, map_zero, add_zero]
    | dyadic =>
      simp only [oddPlaceProjHom, DirectSum.toAddMonoid_of, AddMonoidHom.zero_apply, map_zero,
        add_zero]
      have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic s) .real = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (by decide)
      have h2 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic s) .dyadic = s :=
        DirectSum.of_eq_same _ _
      rw [h1, h2, map_zero, zero_add]
    | oddPrime p =>
      simp only [oddPlaceProjHom, oddSignIdelicHom, DirectSum.toAddMonoid_of]
      have h1 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) (.oddPrime p) s) .real =
          0 := DirectSum.of_eq_of_ne _ _ _ (fun h ↦ by cases h)
      have h2 : (DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) (.oddPrime p) s) .dyadic =
          0 := DirectSum.of_eq_of_ne _ _ _ (fun h ↦ by cases h)
      rw [h1, h2, map_zero, map_zero, add_zero, zero_add]
  | add ξ₁ ξ₂ ih₁ ih₂ =>
    have hreal : (ξ₁ + ξ₂) .real = ξ₁ .real + ξ₂ .real := rfl
    have hdyadic : (ξ₁ + ξ₂) .dyadic = ξ₁ .dyadic + ξ₂ .dyadic := rfl
    rw [hreal, hdyadic, map_add, map_add, map_add, map_add]
    conv_lhs => rw [ih₁, ih₂]
    abel

/-- **Moore's exactness identity** (`\label{thm:moore-exactness}`(iii), Moore Theorem 7.4):
$\mathrm{im}(\mathrm{loc}) = \ker(\Pi_{\mathbb{Q}})$ inside $\mathcal{J}_2(\mathbb{Q})$. -/
theorem range_mooreLocalizationHom_eq_ker :
    mooreLocalizationHom.range = mooreGlobalProductHom.ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker]
    exact mooreGlobalProductHom_mooreLocalizationHom x
  · intro ξ hξ
    rw [AddMonoidHom.mem_ker] at hξ
    obtain ⟨d, hd⟩ := oddEulerDirectSumHom_surjective (oddPlaceProjHom ξ)
    let x : MilnorKGroup ℚ 2 := TatePrimeFilter.milnorK2RatEquiv.symm (ξ .real, d)
    have hx_eq : TatePrimeFilter.milnorK2RatEquiv x = (ξ .real, d) :=
      TatePrimeFilter.milnorK2RatEquiv.apply_symm_apply (ξ .real, d)
    have hx_real : ratRealAddHom x = ξ .real := by
      rw [ratRealAddHom_eq_ratArchimedeanAddHom, ← TatePrimeFilter.fst_milnorK2RatEquiv, hx_eq]
    have hx_tame : TatePrimeFilter.oddTameDirectSumHom x = d := by
      change (TatePrimeFilter.milnorK2RatEquiv x).2 = d
      rw [hx_eq]
    have hx_odd : oddEulerIdelicHom (TatePrimeFilter.oddTameDirectSumHom x) =
        oddSignIdelicHom (oddPlaceProjHom ξ) := by
      rw [hx_tame, ← oddSignIdelicHom_comp_oddEulerDirectSumHom, AddMonoidHom.comp_apply, hd]
    have hloc_sum : ξ .real + ratDyadicAddHom x +
        mooreGlobalProductHom (oddSignIdelicHom (oddPlaceProjHom ξ)) = 0 := by
      have h0 := mooreGlobalProductHom_mooreLocalizationHom x
      rwa [mooreLocalizationHom_def, hx_real, hx_odd, map_add, map_add, mooreGlobalProductHom_of,
        mooreGlobalProductHom_of] at h0
    have hξ_sum : ξ .real + ξ .dyadic +
        mooreGlobalProductHom (oddSignIdelicHom (oddPlaceProjHom ξ)) = 0 := by
      have h0 := hξ
      conv_lhs at h0 => rw [idelic_decomp ξ]
      rwa [map_add, map_add, mooreGlobalProductHom_of, mooreGlobalProductHom_of] at h0
    have hdyadic : ratDyadicAddHom x = ξ .dyadic := by
      have hsub : (ξ .real + ratDyadicAddHom x +
          mooreGlobalProductHom (oddSignIdelicHom (oddPlaceProjHom ξ))) -
          (ξ .real + ξ .dyadic +
            mooreGlobalProductHom (oddSignIdelicHom (oddPlaceProjHom ξ))) = 0 := by
        rw [hloc_sum, hξ_sum, sub_self]
      have hdiff : ratDyadicAddHom x - ξ .dyadic = 0 := by
        calc
          ratDyadicAddHom x - ξ .dyadic =
              (ξ .real + ratDyadicAddHom x +
                mooreGlobalProductHom (oddSignIdelicHom (oddPlaceProjHom ξ))) -
              (ξ .real + ξ .dyadic +
                mooreGlobalProductHom (oddSignIdelicHom (oddPlaceProjHom ξ))) := by abel
          _ = 0 := hsub
      exact sub_eq_zero.mp hdiff
    refine ⟨x, ?_⟩
    rw [mooreLocalizationHom_def, hx_real, hdyadic, hx_odd, ← idelic_decomp ξ]

/-- **`Function.Exact` formulation of Moore's reciprocity sequence**
(`\label{thm:moore-exactness}`(iii)): `mooreLocalizationHom` and `mooreGlobalProductHom` form an
exact pair $K_2^{\mathrm{M}}(\mathbb{Q}) \to \mathcal{J}_2(\mathbb{Q}) \to
\mathrm{Additive}(\mathbb{Z}^\times)$. -/
theorem exact_mooreLocalization_mooreGlobalProduct :
    Function.Exact mooreLocalizationHom mooreGlobalProductHom := by
  intro ξ
  rw [← AddMonoidHom.mem_ker, ← AddMonoidHom.coe_range, range_mooreLocalizationHom_eq_ker]
  rfl

/-- **Moore's reciprocity cokernel isomorphism** (`\label{thm:moore-exactness}`(iii)):
$\mathcal{J}_2(\mathbb{Q}) / \mathrm{im}(\mathrm{loc}) \simeq_+
\mathrm{Additive}(\mathbb{Z}^\times) \simeq \mu_2(\mathbb{Q})$. -/
noncomputable def mooreReciprocityCokernelEquiv :
    (RatIdelicSignGroup ⧸ mooreLocalizationHom.range) ≃+ Additive ℤˣ :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift mooreLocalizationHom.range mooreGlobalProductHom fun _ hξ ↦
      AddMonoidHom.mem_ker.mp (range_mooreLocalizationHom_eq_ker ▸ hξ))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [QuotientAddGroup.eq_zero_iff, range_mooreLocalizationHom_eq_ker, AddMonoidHom.mem_ker]
      exact hq,
     fun s ↦ by
      obtain ⟨ξ, rfl⟩ := mooreGlobalProductHom_surjective s
      exact ⟨QuotientAddGroup.mk ξ, rfl⟩⟩

/-- Evaluation of `mooreReciprocityCokernelEquiv` on the coset of $\xi \in
\mathcal{J}_2(\mathbb{Q})$. -/
@[simp] theorem mooreReciprocityCokernelEquiv_mk (ξ : RatIdelicSignGroup) :
    mooreReciprocityCokernelEquiv (QuotientAddGroup.mk ξ) = mooreGlobalProductHom ξ := rfl

/-- Explicit unfolding of `mooreReciprocityCokernelEquiv`. -/
theorem mooreReciprocityCokernelEquiv_def :
    (mooreReciprocityCokernelEquiv :
      (RatIdelicSignGroup ⧸ mooreLocalizationHom.range) →+ Additive ℤˣ) =
    QuotientAddGroup.lift mooreLocalizationHom.range mooreGlobalProductHom (fun _ hξ ↦
      AddMonoidHom.mem_ker.mp (range_mooreLocalizationHom_eq_ker ▸ hξ)) := rfl

/-- **Characterization of $\ker(\mathrm{loc})$** (`\label{thm:moore-exactness}`(iv)): a class
$x \in K_2^{\mathrm{M}}(\mathbb{Q})$ lies in the kernel of `mooreLocalizationHom` if and only if
its real sign component vanishes and, at every odd prime $p \neq 2$, its tame residue
$\partial_p(x) \in (\mathbb{Z}/p\mathbb{Z})^\times$ is a square. -/
theorem mem_ker_mooreLocalizationHom_iff (x : MilnorKGroup ℚ 2) :
    x ∈ mooreLocalizationHom.ker ↔
      ratRealAddHom x = 0 ∧
        ∀ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2},
          IsSquare (Additive.toMul (@TatePrimeFilter.ratTameAddHom p.1 ⟨p.2.1⟩ x)) := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hx0
    refine ⟨?_, fun p ↦ ?_⟩
    · rw [← mooreLocalizationHom_real, hx0]
      rfl
    · rw [← oddEulerAddHom_eq_zero_iff_isSquare, ← AddMonoidHom.comp_apply,
        ← ratOddAddHom_eq_comp_ratTameAddHom, ← mooreLocalizationHom_oddPrime, hx0]
      rfl
  · rintro ⟨hreal, hsq⟩
    have hodd_zero : oddEulerIdelicHom (TatePrimeFilter.oddTameDirectSumHom x) = 0 := by
      refine DFinsupp.ext fun v ↦ ?_
      cases v with
      | real => exact oddEulerIdelicHom_real _
      | dyadic => exact oddEulerIdelicHom_dyadic _
      | oddPrime p =>
        rw [oddEulerIdelicHom_oddPrime, TatePrimeFilter.oddTameDirectSumHom_apply]
        exact (oddEulerAddHom_eq_zero_iff_isSquare p _).mpr (hsq p)
    have hdyad_only : mooreLocalizationHom x =
        DirectSum.of (fun _ : RatNoncomplexPlace ↦ Additive ℤˣ) .dyadic (ratDyadicAddHom x) := by
      rw [mooreLocalizationHom_def, hreal, hodd_zero, map_zero, zero_add, add_zero]
    have hdyad_zero : ratDyadicAddHom x = 0 := by
      have hprod := mooreGlobalProductHom_mooreLocalizationHom x
      rwa [hdyad_only, mooreGlobalProductHom_of] at hprod
    rw [hdyad_only, hdyad_zero, map_zero]

/-- Every $2$-multiple in $K_2^{\mathrm{M}}(\mathbb{Q})$ lies in $\ker(\mathrm{loc})$ because
$\mathcal{J}_2(\mathbb{Q})$ has exponent $2$. -/
theorem two_nsmul_mem_ker_mooreLocalizationHom (x : MilnorKGroup ℚ 2) :
    (2 : ℕ) • x ∈ mooreLocalizationHom.ker := by
  rw [AddMonoidHom.mem_ker, map_nsmul]
  refine DFinsupp.ext fun v ↦ ?_
  change (2 : ℕ) • (mooreLocalizationHom x v) = 0
  exact two_nsmul_additive_intUnits (mooreLocalizationHom x v)

private theorem two_natCast_zmod5_ne_zero : ((2 : ℕ) : ZMod 5) ≠ 0 := by
  decide

private theorem two_natCast_sq_zmod5_ne_one : (((2 : ℕ) : ZMod 5) ^ 2) ≠ 1 := by
  decide

/-- **Non-triviality of $\ker(\mathrm{loc})$** (`\label{thm:moore-exactness}`(iv)): the element
$2 \cdot \{2, 5\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ lies in $\ker(\mathrm{loc})$ while
$2 \cdot \{2, 5\} \neq 0$ (witnessed by $2^2 \equiv 4 \not\equiv 1 \pmod 5$). -/
theorem two_nsmul_symbol₂_two_five_mem_ker_and_ne_zero :
    (2 : ℕ) • symbol₂ twoRatUnit (@primeRatUnit 5 ⟨by decide⟩) ∈ mooreLocalizationHom.ker ∧
      (2 : ℕ) • symbol₂ twoRatUnit (@primeRatUnit 5 ⟨by decide⟩) ≠ 0 := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2_nz : (2 : ℕ) ≠ 0 := by decide
  have h5_nz : (5 : ℕ) ≠ 0 := by decide
  have h2_eq : twoRatUnit = TatePrimeFilter.natRatUnit 2 h2_nz :=
    Units.ext (by simp [val_twoRatUnit])
  have h5_eq : @primeRatUnit 5 h5 = TatePrimeFilter.natRatUnit 5 h5_nz :=
    Units.ext (by simp)
  refine ⟨two_nsmul_mem_ker_mooreLocalizationHom _, fun hzero ↦ ?_⟩
  have htame := congrArg (@TatePrimeFilter.ratTameAddHom 5 h5) hzero
  rw [map_zero, map_nsmul, h2_eq, h5_eq,
    @TatePrimeFilter.ratTameAddHom_natRatUnit_prime 5 h5 2 h2_nz two_natCast_zmod5_ne_zero]
    at htame
  have hpow : Additive.toMul
      ((2 : ℕ) • Additive.ofMul (Units.mk0 ((2 : ℕ) : ZMod 5) two_natCast_zmod5_ne_zero)) = 1 := by
    rw [htame, toMul_zero]
  rw [toMul_nsmul, toMul_ofMul] at hpow
  have hval :
      ((Units.mk0 ((2 : ℕ) : ZMod 5) two_natCast_zmod5_ne_zero ^ 2 : (ZMod 5)ˣ) : ZMod 5) = 1 :=
    congrArg Units.val hpow
  rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hval
  exact two_natCast_sq_zmod5_ne_one hval

/-! ### 4. Moore's Uniqueness Theorem and Tate's $K_2$ Deduction of Quadratic Reciprocity -/

/-- **Pointwise Moore uniqueness for the wild dyadic symbol**
(`\label{thm:moore-uniqueness-tate-k2}`(i), Moore §7; Milnor §11): any pairing
$c : \mathbb{Q}^\times \times \mathbb{Q}^\times \to \mathbb{Z}^\times$ satisfying the global
product relation $(a, b)_\infty \cdot c(a, b) \cdot \prod_{p \neq 2} (a, b)_p = 1$ on all pairs
$(a, b) \in \mathbb{Q}^\times \times \mathbb{Q}^\times$ coincides identically with
`ratDyadicHilbert`. -/
theorem moore_uniqueness_dyadicSymbol {c : ℚˣ → ℚˣ → ℤˣ}
    (hprod : ∀ a b : ℚˣ,
      ratRealHilbert a b * c a b *
        (∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) = 1) :
    c = ratDyadicHilbert := by
  funext a b
  have h1 := hprod a b
  have h2 := hilbertQuadraticProductLaw a b
  have heq : (ratRealHilbert a b *
      ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) * c a b =
    (ratRealHilbert a b *
      ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) *
      ratDyadicHilbert a b := by
    calc
      (ratRealHilbert a b *
          ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) *
          c a b =
        ratRealHilbert a b * c a b *
          ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b := by
          ac_rfl
      _ = 1 := h1
      _ = ratRealHilbert a b * ratDyadicHilbert a b *
          ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b :=
          h2.symm
      _ = (ratRealHilbert a b *
          ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) *
          ratDyadicHilbert a b := by
          ac_rfl
  exact mul_left_cancel heq

private def steinbergLeftHom {s : ℚˣ → ℚˣ → ℤˣ} (hs : TauCeti.IsSteinbergSymbol s)
    (b : ℚˣ) : ℚˣ →* ℤˣ where
  toFun a := s a b
  map_one' := hs.map_one_left b
  map_mul' a₁ a₂ := hs.map_mul_left a₁ a₂ b

private def steinbergRightHom {s : ℚˣ → ℚˣ → ℤˣ} (hs : TauCeti.IsSteinbergSymbol s)
    (a : ℚˣ) : ℚˣ →* ℤˣ where
  toFun b := s a b
  map_one' := hs.map_one_right a
  map_mul' b₁ b₂ := hs.map_mul_right a b₁ b₂

/-- **Moore's generator-level uniqueness theorem for the wild dyadic Steinberg symbol**
(`\label{thm:moore-uniqueness-tate-k2}`(i), Moore §7; Milnor §11): if
$c : \mathbb{Q}^\times \times \mathbb{Q}^\times \to \mathbb{Z}^\times$ is a **Steinberg symbol**
satisfying the global reciprocity product identity on the fundamental generator pairs $(-1, -1)$,
$(-1, p)$, $(2, p)$, and $(p, q)$ ($p \neq q$ odd primes) — without assuming it at $(-1, 2)$,
$(2, 2)$, or $(p, p)$ — then the Steinberg laws $c(-1, 2) = 1$, $c(a, a) = c(a, -1)$, symmetry, and
bimultiplicativity force $c = (-, -)_2$ on all of $\mathbb{Q}^\times \times \mathbb{Q}^\times$. -/
theorem moore_uniqueness_dyadicSteinbergSymbol {c : ℚˣ → ℚˣ → ℤˣ}
    (hc : TauCeti.IsSteinbergSymbol c)
    (h_neg_one :
      ratRealHilbert (-1) (-1) * c (-1) (-1) *
        (∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}),
          @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 (-1) (-1)) = 1)
    (h_neg_odd : ∀ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2},
      ratRealHilbert (-1) (@primeRatUnit p.1 ⟨p.2.1⟩) *
        c (-1) (@primeRatUnit p.1 ⟨p.2.1⟩) *
        (∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}),
          @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 (-1) (@primeRatUnit p.1 ⟨p.2.1⟩)) = 1)
    (h_two_odd : ∀ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2},
      ratRealHilbert twoRatUnit (@primeRatUnit p.1 ⟨p.2.1⟩) *
        c twoRatUnit (@primeRatUnit p.1 ⟨p.2.1⟩) *
        (∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}),
          @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 twoRatUnit (@primeRatUnit p.1 ⟨p.2.1⟩)) = 1)
    (h_odd_odd : ∀ p q : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, p.1 ≠ q.1 →
      ratRealHilbert (@primeRatUnit p.1 ⟨p.2.1⟩) (@primeRatUnit q.1 ⟨q.2.1⟩) *
        c (@primeRatUnit p.1 ⟨p.2.1⟩) (@primeRatUnit q.1 ⟨q.2.1⟩) *
        (∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}),
          @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2
            (@primeRatUnit p.1 ⟨p.2.1⟩) (@primeRatUnit q.1 ⟨q.2.1⟩)) = 1) :
    c = ratDyadicHilbert := by
  have hd : TauCeti.IsSteinbergSymbol ratDyadicHilbert := isSteinbergSymbol_ratDyadicHilbert
  have eq_of_prod : ∀ {a b : ℚˣ},
      ratRealHilbert a b * c a b *
        (∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b) = 1 →
      c a b = ratDyadicHilbert a b := by
    intro a b h1
    have h2 := hilbertQuadraticProductLaw a b
    have heq : (ratRealHilbert a b *
        ∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b) *
          c a b =
      (ratRealHilbert a b *
        ∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b) *
          ratDyadicHilbert a b := by
      calc
        (ratRealHilbert a b *
            ∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b) *
            c a b =
          ratRealHilbert a b * c a b *
            ∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b := by
            ac_rfl
        _ = 1 := h1
        _ = ratRealHilbert a b * ratDyadicHilbert a b *
            ∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b :=
            h2.symm
        _ = (ratRealHilbert a b *
            ∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}), @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 a b) *
            ratDyadicHilbert a b := by
            ac_rfl
    exact mul_left_cancel heq
  have hc_symm : ∀ a b : ℚˣ, c b a = c a b :=
    fun a b ↦ (hc.map_symm a b).trans (intUnits_inv_eq_self _)
  have hd_symm : ∀ a b : ℚˣ, ratDyadicHilbert b a = ratDyadicHilbert a b :=
    fun a b ↦ (hd.map_symm a b).trans (intUnits_inv_eq_self _)
  have hc_neg_two : c (-1) twoRatUnit = ratDyadicHilbert (-1) twoRatUnit := by
    have hne : (1 : ℚ) - ((-1 : ℚˣ) : ℚ) ≠ 0 := by norm_num
    have hu : Units.mk0 ((1 : ℚ) - ((-1 : ℚˣ) : ℚ)) hne = twoRatUnit := by
      apply Units.ext
      norm_num [val_twoRatUnit]
    have hst := hc.map_steinberg (-1 : ℚˣ) hne
    rw [hu] at hst
    rw [hst, ratDyadicHilbert_neg_one_two]
  have hc_two_two : c twoRatUnit twoRatUnit = ratDyadicHilbert twoRatUnit twoRatUnit := by
    rw [hc.map_self, hd.map_self, hc_symm (-1) twoRatUnit, hd_symm (-1) twoRatUnit, hc_neg_two]
  let G : Set ℚˣ := {(-1 : ℚˣ), twoRatUnit} ∪
    Set.range (fun p : {p : ℕ // p.Prime ∧ p ≠ 2} ↦ @primeRatUnit p.1 ⟨p.2.1⟩)
  have hG_gen : ∀ g₁ ∈ G, ∀ g₂ ∈ G, c g₁ g₂ = ratDyadicHilbert g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂
    rcases hg₁ with (rfl | rfl) | ⟨p, rfl⟩
    · rcases hg₂ with (rfl | rfl) | ⟨q, rfl⟩
      · exact eq_of_prod h_neg_one
      · exact hc_neg_two
      · exact eq_of_prod (h_neg_odd q)
    · rcases hg₂ with (rfl | rfl) | ⟨q, rfl⟩
      · rw [hc_symm (-1) twoRatUnit, hd_symm (-1) twoRatUnit, hc_neg_two]
      · exact hc_two_two
      · exact eq_of_prod (h_two_odd q)
    · rcases hg₂ with (rfl | rfl) | ⟨q, rfl⟩
      · rw [hc_symm (-1), hd_symm (-1)]
        exact eq_of_prod (h_neg_odd p)
      · rw [hc_symm twoRatUnit, hd_symm twoRatUnit]
        exact eq_of_prod (h_two_odd p)
      · by_cases hpq : p.1 = q.1
        · have hpq' : p = q := Subtype.ext hpq
          subst hpq'
          rw [hc.map_self, hd.map_self, hc_symm (-1), hd_symm (-1)]
          exact eq_of_prod (h_neg_odd p)
        · exact eq_of_prod (h_odd_odd p q hpq)
  have hG_right : ∀ g₁ ∈ G, ∀ b : ℚˣ, c g₁ b = ratDyadicHilbert g₁ b := by
    intro g₁ hg₁ b
    have hb : b ∈ Subgroup.closure G := by
      rw [ratUnits_closure_generators]
      trivial
    change steinbergRightHom hc g₁ b = steinbergRightHom hd g₁ b
    induction hb using Subgroup.closure_induction with
    | mem x hx => exact hG_gen g₁ hg₁ x hx
    | one => rw [map_one, map_one]
    | mul x y _ _ ihx ihy => rw [map_mul, map_mul, ihx, ihy]
    | inv x _ ihx => rw [map_inv, map_inv, ihx]
  funext a b
  have ha : a ∈ Subgroup.closure G := by
    rw [ratUnits_closure_generators]
    trivial
  change steinbergLeftHom hc b a = steinbergLeftHom hd b a
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact hG_right x hx b
  | one => rw [map_one, map_one]
  | mul x y _ _ ihx ihy => rw [map_mul, map_mul, ihx, ihy]
  | inv x _ ihx => rw [map_inv, map_inv, ihx]

/-- Additive target sign-and-Euler homomorphism on Tate's decomposition
$\mathrm{Additive}(\mathbb{Z}^\times) \times \bigoplus_{p \neq 2}
\mathrm{Additive}((\mathbb{Z}/p\mathbb{Z})^\times) \to_+ \mathrm{Additive}(\mathbb{Z}^\times)$. -/
noncomputable def tateTargetSignHom :
    Additive ℤˣ × (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ) →+ Additive ℤˣ :=
  (AddMonoidHom.fst (Additive ℤˣ)
      (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ)) +
    tateOddEulerSumHom.comp
      (AddMonoidHom.snd (Additive ℤˣ)
        (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ))

/-- Explicit unfolding of `tateTargetSignHom`. -/
theorem tateTargetSignHom_def
    (z : Additive ℤˣ × (⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, Additive (ZMod p.1)ˣ)) :
    tateTargetSignHom z = z.1 + tateOddEulerSumHom z.2 := rfl

/-- **Tate's intrinsic $K_2(\mathbb{Q})$ dyadic character**
(`\label{thm:moore-uniqueness-tate-k2}`(ii)): multiplicative homomorphism
$\mathrm{Multiplicative}(K_2^{\mathrm{M}}(\mathbb{Q})) \to_* \mathbb{Z}^\times$ defined purely by
composing `tateTargetSignHom` with Tate's Euclidean homomorphism `TatePrimeFilter.milnorK2RatHom`
(without invoking quadratic reciprocity). -/
noncomputable def tateAlgebraicDyadicK2Hom :
    Multiplicative (MilnorKGroup ℚ 2) →* ℤˣ where
  toFun z := Additive.toMul (tateTargetSignHom (TatePrimeFilter.milnorK2RatHom (z.toAdd)))
  map_one' := by rw [toAdd_one, map_zero, map_zero, toMul_zero]
  map_mul' z₁ z₂ := by rw [toAdd_mul, map_add, map_add, toMul_add]

/-- Explicit unfolding of `tateAlgebraicDyadicK2Hom`
(`\label{thm:moore-uniqueness-tate-k2}`(ii)). -/
theorem tateAlgebraicDyadicK2Hom_def (z : Multiplicative (MilnorKGroup ℚ 2)) :
    tateAlgebraicDyadicK2Hom z =
      Additive.toMul (tateTargetSignHom (TatePrimeFilter.milnorK2RatHom z.toAdd)) := rfl

/-- **Tate's intrinsic algebraic dyadic Steinberg symbol**
$c_{\mathrm{Tate}} : \mathbb{Q}^\times \times \mathbb{Q}^\times \to \mathbb{Z}^\times$
(`\label{thm:moore-uniqueness-tate-k2}`(ii)), induced from `tateAlgebraicDyadicK2Hom` via
Matsumoto–Milnor universality. -/
noncomputable def tateAlgebraicDyadicSymbol (a b : ℚˣ) : ℤˣ :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ tateAlgebraicDyadicK2Hom).1 a b

/-- Explicit unfolding of `tateAlgebraicDyadicSymbol`. -/
theorem tateAlgebraicDyadicSymbol_def (a b : ℚˣ) :
    tateAlgebraicDyadicSymbol a b =
      (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ tateAlgebraicDyadicK2Hom).1 a b := rfl

/-- `tateAlgebraicDyadicSymbol` is a Steinberg symbol on $\mathbb{Q}^\times$, proved purely from
Tate's Euclidean structure of $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem isSteinbergSymbol_tateAlgebraicDyadicSymbol :
    TauCeti.IsSteinbergSymbol tateAlgebraicDyadicSymbol :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ tateAlgebraicDyadicK2Hom).2

/-- Closed product formula for `tateAlgebraicDyadicSymbol a b` in terms of the real and odd-prime
symbols. -/
theorem tateAlgebraicDyadicSymbol_eq_real_mul_oddProd (a b : ℚˣ) :
    tateAlgebraicDyadicSymbol a b =
      ratRealHilbert a b *
        ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b := by
  rw [tateAlgebraicDyadicSymbol_def, MilnorKTheory.steinbergSymbolEquiv_apply,
    tateAlgebraicDyadicK2Hom_def, toAdd_ofAdd, tateTargetSignHom_def,
    TatePrimeFilter.fst_milnorK2RatHom, ← ratRealAddHom_eq_ratArchimedeanAddHom,
    ratRealAddHom_symbol₂]
  change Additive.toMul
      (Additive.ofMul (ratRealHilbert a b) +
        tateOddEulerSumHom (TatePrimeFilter.oddTameDirectSumHom (symbol₂ a b))) = _
  rw [tateOddEulerSumHom_symbol₂, toMul_add, toMul_ofMul, toMul_ofMul]

/-- `tateAlgebraicDyadicSymbol` satisfies the global reciprocity product relation identically by
construction ($\varepsilon^2 = 1$ in $\mathbb{Z}^\times$, without assuming quadratic
reciprocity). -/
theorem tateAlgebraicDyadicSymbol_product_eq_one (a b : ℚˣ) :
    ratRealHilbert a b * tateAlgebraicDyadicSymbol a b *
      (∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b) = 1 := by
  rw [tateAlgebraicDyadicSymbol_eq_real_mul_oddProd]
  let P : ℤˣ := ∏ᶠ (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}), @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b
  change ratRealHilbert a b * (ratRealHilbert a b * P) * P = 1
  calc
    ratRealHilbert a b * (ratRealHilbert a b * P) * P =
        (ratRealHilbert a b * ratRealHilbert a b) * (P * P) := by ac_rfl
    _ = 1 := by rw [intUnits_mul_self, intUnits_mul_self, mul_one]

/-- **Identification of Tate's algebraic $K_2$ symbol with the dyadic Hilbert symbol**
(`\label{thm:moore-uniqueness-tate-k2}`(ii)): $c_{\mathrm{Tate}} = (-, -)_2$ on all of
$\mathbb{Q}^\times \times \mathbb{Q}^\times$. -/
theorem tateAlgebraicDyadicSymbol_eq_ratDyadicHilbert :
    tateAlgebraicDyadicSymbol = ratDyadicHilbert :=
  moore_uniqueness_dyadicSymbol tateAlgebraicDyadicSymbol_product_eq_one

/-- **Tate's $K_2(\mathbb{Q})$ deduction of Gauss's quadratic reciprocity law**
(`\label{thm:moore-uniqueness-tate-k2}`(ii), Milnor §11 Corollary 11.10): evaluating
`tateAlgebraicDyadicSymbol = ratDyadicHilbert` on distinct odd primes $p \neq q$ yields
$(p / q)(q / p) = (-1)^{((p - 1)/2)((q - 1)/2)}$. -/
theorem quadraticReciprocity_from_tateK2 (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  let hp_sub : {r : ℕ // Nat.Prime r ∧ r ≠ 2} := ⟨p, Fact.out, hp⟩
  let hq_sub : {r : ℕ // Nat.Prime r ∧ r ≠ 2} := ⟨q, Fact.out, hq⟩
  have hqp_ne : hq_sub ≠ hp_sub := fun h ↦ hpq (congrArg Subtype.val h).symm
  have hprod_eval :
      (∏ᶠ (r : {r : ℕ // Nat.Prime r ∧ r ≠ 2}),
        @ratOddHilbert r.1 ⟨r.2.1⟩ r.2.2 (primeRatUnit p) (primeRatUnit q)) =
      ratOddHilbert q hq (primeRatUnit p) (primeRatUnit q) *
        ratOddHilbert p hp (primeRatUnit q) (primeRatUnit p) := by
    classical
    rw [finprod_eq_prod_of_mulSupport_subset _
      (s := ({hq_sub, hp_sub} : Finset {r : ℕ // Nat.Prime r ∧ r ≠ 2}))]
    · rw [Finset.prod_pair hqp_ne]
      congr 1
      rw [(isSteinbergSymbol_ratOddHilbert p hp).map_symm, intUnits_inv_eq_self]
    · intro r hr
      rw [Function.mem_mulSupport] at hr
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have : Fact r.1.Prime := ⟨r.2.1⟩
      have hnp : ¬ (r.1 : ℤ) ∣ (primeRatUnit p : ℚ).num := by
        rw [show (primeRatUnit p : ℚ).num = (p : ℤ) by simp]
        exact fun hd ↦ hnot.2 (Subtype.ext ((Nat.dvd_prime (Fact.out : p.Prime)).mp
          (Int.ofNat_dvd.mp hd) |>.resolve_left r.2.1.ne_one))
      have hdp : ¬ r.1 ∣ (primeRatUnit p : ℚ).den := by
        rw [show (primeRatUnit p : ℚ).den = 1 by simp]
        exact r.2.1.not_dvd_one
      have hnq : ¬ (r.1 : ℤ) ∣ (primeRatUnit q : ℚ).num := by
        rw [show (primeRatUnit q : ℚ).num = (q : ℤ) by simp]
        exact fun hd ↦ hnot.1 (Subtype.ext ((Nat.dvd_prime (Fact.out : q.Prime)).mp
          (Int.ofNat_dvd.mp hd) |>.resolve_left r.2.1.ne_one))
      have hdq : ¬ r.1 ∣ (primeRatUnit q : ℚ).den := by
        rw [show (primeRatUnit q : ℚ).den = 1 by simp]
        exact r.2.1.not_dvd_one
      exact hr (ratOddHilbert_units_eq_one r.1 r.2.2 hnp hdp hnq hdq)
  have htate : tateAlgebraicDyadicSymbol (primeRatUnit p) (primeRatUnit q) =
      ratDyadicHilbert (primeRatUnit p) (primeRatUnit q) :=
    congrFun (congrFun tateAlgebraicDyadicSymbol_eq_ratDyadicHilbert (primeRatUnit p))
      (primeRatUnit q)
  rw [tateAlgebraicDyadicSymbol_eq_real_mul_oddProd, ratRealHilbert_prime_prime, one_mul,
    hprod_eval, ratDyadicHilbert_oddPrime_oddPrime p q hp hq] at htate
  have hcast := congrArg (fun ε : ℤˣ ↦ (ε : ℤ)) htate
  rw [Units.val_mul, coe_ratOddHilbert_prime_self q p hq hpq,
    coe_ratOddHilbert_prime_self p q hp hpq.symm, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at hcast
  exact hcast

end NumberTheory.KTheory.MooreReciprocityKernel
