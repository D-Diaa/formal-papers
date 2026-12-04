module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.Alcove
public import PaperLib.RepresentationTheory.ModPGeometricSatake.FrobeniusTwist.Twist
public import PaperLib.RepresentationTheory.ModPGeometricSatake.Steinberg.Basic

/-!
# Donkin–Steinberg Character Factorization and Base-`p` Digit Formulas

This module develops the multiplicative highest-weight closure, Donkin–Steinberg tensor character
products, and base-`p` digit / Steinberg specializations over weight lattices:

1. **Donkin–Steinberg tensor character products**:
   for digit characters `digits : ℕ → AddMonoidAlgebra R Λ`,
   `AddMonoidAlgebra.donkinSteinbergChar p r digits` forms the tensor character product
   `∏ k ∈ Finset.range r, nsmulBialgHom R Λ (p ^ k) (digits k)`.
2. **Multiplicative closure and modulo-`p` Frobenius factorization**:
   over any additive commutative monoid `Λ` equipped with a translation-invariant cancellative
   partial order (`[IsCancelAdd Λ] [IsOrderedAddMonoid Λ]`, satisfied both by `ℕ` and by
   `RootPairing.DominanceWeight b`), `AddMonoidAlgebra.IsUnitriangularBelow` is closed under `1`,
   convolution multiplication, finite products, injective `n`-scaling
   `AddMonoidAlgebra.nsmulBialgHom`, and `r`-fold Donkin–Steinberg products
   `donkinSteinbergChar`, and modulo-`p` reduction turns `donkinSteinbergChar` into the product of
   `(p ^ k)`-th powers.
3. **Base-`p` digit and Steinberg specializations with `SL₂` witnesses**:
   transporting characters along `RootPairing.Base.dominanceCharEquiv` specializes
   `isUnitriangularBelow_donkinSteinbergChar` to `Alcove`'s base-`p` digit expansion `pBaseDigit b`
   and Steinberg weights `steinbergWeight p r ρ₀`, accompanied by `[Nontrivial]` positive and
   negative witnesses on `SL₂` (`slTwoBase`).

## Main declarations

* `AddMonoidAlgebra.donkinSteinbergChar`, `AddMonoidAlgebra.donkinSteinbergChar_def`,
  `AddMonoidAlgebra.donkinSteinbergChar_zero`, `AddMonoidAlgebra.donkinSteinbergChar_succ`,
  `AddMonoidAlgebra.donkinSteinbergChar_one`: Donkin–Steinberg tensor character product and
  recursion API.
* `AddMonoidAlgebra.isUnitriangularBelow_one`, `AddMonoidAlgebra.IsUnitriangularBelow.mul`,
  `AddMonoidAlgebra.isUnitriangularBelow_prod`,
  `AddMonoidAlgebra.IsUnitriangularBelow.map_nsmulBialgHom`,
  `AddMonoidAlgebra.isUnitriangularBelow_donkinSteinbergChar`,
  `AddMonoidAlgebra.isUnitriangularBelow_donkinSteinbergChar_of_isAddTorsionFree`,
  `AddMonoidAlgebra.mapRingHom_zmod_donkinSteinbergChar`: multiplicative and scaling closure,
  Donkin–Steinberg highest-weight character theorem, and modulo-`p` Frobenius factorization.
* `RootPairing.Base.dominanceCharEquiv`,
  `RootPairing.Base.isUnitriangularBelow_donkinSteinbergChar_pBaseDigit`,
  `RootPairing.Base.isUnitriangularBelow_donkinSteinbergChar_steinbergWeight`,
  `RootPairing.Base.slTwo_dominanceLE_witness`,
  `RootPairing.Base.slTwo_donkinSteinberg_char_witness`: dominance character-ring transport,
  base-`p` digit and Steinberg specializations, and `SL₂` witnesses.
-/

@[expose] public section

/-! ### Donkin–Steinberg products and multiplicative closure in `AddMonoidAlgebra` -/

namespace AddMonoidAlgebra

section DonkinSteinbergDef

variable {R Λ : Type*} [CommSemiring R] [AddCommMonoid Λ]

/-- The **Donkin–Steinberg tensor character product**
`∏ k ∈ Finset.range r, nsmulBialgHom R Λ (p ^ k) (digits k)` in `AddMonoidAlgebra R Λ` along a
sequence of digit characters `digits : ℕ → AddMonoidAlgebra R Λ`. -/
noncomputable def donkinSteinbergChar (p r : ℕ)
    (digits : ℕ → AddMonoidAlgebra R Λ) : AddMonoidAlgebra R Λ :=
  ∏ k ∈ Finset.range r, nsmulBialgHom R Λ (p ^ k) (digits k)

/-- Definitional expansion of `donkinSteinbergChar p r digits` as the finite product
`∏ k ∈ Finset.range r, nsmulBialgHom R Λ (p ^ k) (digits k)`. -/
theorem donkinSteinbergChar_def (p r : ℕ) (digits : ℕ → AddMonoidAlgebra R Λ) :
    donkinSteinbergChar p r digits =
      ∏ k ∈ Finset.range r, nsmulBialgHom R Λ (p ^ k) (digits k) :=
  rfl

/-- Base case of `donkinSteinbergChar`: the empty product at `r = 0` equals `1`. -/
@[simp, grind =]
theorem donkinSteinbergChar_zero (p : ℕ) (digits : ℕ → AddMonoidAlgebra R Λ) :
    donkinSteinbergChar p 0 digits = 1 := by
  simp [donkinSteinbergChar_def]

/-- Single-step recursion for `donkinSteinbergChar` at `r + 1`. -/
theorem donkinSteinbergChar_succ (p r : ℕ) (digits : ℕ → AddMonoidAlgebra R Λ) :
    donkinSteinbergChar p (r + 1) digits =
      donkinSteinbergChar p r digits * nsmulBialgHom R Λ (p ^ r) (digits r) := by
  rw [donkinSteinbergChar_def, Finset.prod_range_succ, ← donkinSteinbergChar_def]

/-- Single-digit specialization of `donkinSteinbergChar`: at `r = 1`, the product reduces to
`digits 0`. -/
@[simp, grind =]
theorem donkinSteinbergChar_one (p : ℕ) (digits : ℕ → AddMonoidAlgebra R Λ) :
    donkinSteinbergChar p 1 digits = digits 0 := by
  rw [donkinSteinbergChar_succ, donkinSteinbergChar_zero, one_mul, pow_zero, nsmulBialgHom_one,
    BialgHom.id_apply]

end DonkinSteinbergDef

section MultiplicativeClosure

/-- The multiplicative identity `1 = e ^ 0` in `AddMonoidAlgebra R Λ` is unitriangularly supported
below `0 : Λ`. -/
theorem isUnitriangularBelow_one {R Λ : Type*} [Semiring R] [AddZeroClass Λ] [Preorder Λ] :
    IsUnitriangularBelow (0 : Λ) (1 : AddMonoidAlgebra R Λ) := by
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · rw [one_def, coeff_single, Finsupp.single_eq_same]
  · have h := support_coeff_one_subset hμ
    rw [Finset.mem_zero] at h
    exact h.le

/-- **Multiplicative closure of unitriangular formal characters**: over any nontrivial semiring `R`
and additive commutative monoid `Λ` with a translation-invariant cancellative partial order, if
`χ₁` and `χ₂` are unitriangularly supported below `lam₁` and `lam₂`, then `χ₁ * χ₂` is
unitriangularly supported below `lam₁ + lam₂`. -/
theorem IsUnitriangularBelow.mul {R Λ : Type*} [Semiring R] [Nontrivial R]
    [AddCommMonoid Λ] [PartialOrder Λ] [IsCancelAdd Λ] [IsOrderedAddMonoid Λ]
    {lam₁ lam₂ : Λ} {χ₁ χ₂ : AddMonoidAlgebra R Λ}
    (h₁ : IsUnitriangularBelow lam₁ χ₁) (h₂ : IsUnitriangularBelow lam₂ χ₂) :
    IsUnitriangularBelow (lam₁ + lam₂) (χ₁ * χ₂) := by
  classical
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rw [coeff_mul, Finsupp.sum, Finset.sum_eq_single lam₁]
    · rw [Finsupp.sum, Finset.sum_eq_single lam₂]
      · rw [ite_eq_left rfl, h₁.1, h₂.1, mul_one]
      · intro μ₂ _ hne₂
        rw [ite_eq_right_iff]
        intro heq
        exact absurd (add_left_cancel heq) hne₂
      · intro hn₂
        exact absurd h₂.mem_support_self hn₂
    · intro μ₁ hμ₁ hne₁
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun μ₂ hμ₂ ↦ ?_
      rw [ite_eq_right_iff]
      intro heq
      exfalso
      have hle₁ : μ₁ ≤ lam₁ := h₁.2 μ₁ hμ₁
      have hle₂ : μ₂ ≤ lam₂ := h₂.2 μ₂ hμ₂
      have h1 : lam₁ + lam₂ ≤ lam₁ + μ₂ := by
        rw [← heq]
        exact add_le_add_left hle₁ μ₂
      have h2 : lam₁ + μ₂ ≤ lam₁ + lam₂ := add_le_add_right hle₂ lam₁
      have heq₂ : μ₂ = lam₂ := add_left_cancel (le_antisymm h2 h1)
      subst heq₂
      exact hne₁ (add_right_cancel heq)
    · intro hn₁
      exact absurd h₁.mem_support_self hn₁
  · have hmem := support_coeff_mul_subset χ₁ χ₂ hν
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp hmem
    exact (add_le_add_left (h₁.2 μ₁ hμ₁) μ₂).trans (add_le_add_right (h₂.2 μ₂ hμ₂) lam₁)

/-- Finite product closure of `IsUnitriangularBelow` over any `Finset`. -/
theorem isUnitriangularBelow_prod {ι R Λ : Type*} [CommSemiring R] [Nontrivial R]
    [AddCommMonoid Λ] [PartialOrder Λ] [IsCancelAdd Λ] [IsOrderedAddMonoid Λ]
    (s : Finset ι) {w : ι → Λ} {f : ι → AddMonoidAlgebra R Λ}
    (hf : ∀ i ∈ s, IsUnitriangularBelow (w i) (f i)) :
    IsUnitriangularBelow (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.prod_empty] using isUnitriangularBelow_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Weight-scaling closure of unitriangular formal characters**: for `n : ℕ` such that
`n • (·) : Λ → Λ` is injective (in particular for `1 ≤ n` on any torsion-free group `Λ`), if `χ`
is unitriangularly supported below `lam`, then `nsmulBialgHom R Λ n χ` is unitriangularly supported
below `n • lam`. -/
theorem IsUnitriangularBelow.map_nsmulBialgHom {R Λ : Type*} [CommSemiring R]
    [AddCommMonoid Λ] [Preorder Λ] [IsOrderedAddMonoid Λ] {n : ℕ}
    (hinj : Function.Injective (fun x : Λ ↦ n • x)) {lam : Λ} {χ : AddMonoidAlgebra R Λ}
    (hχ : IsUnitriangularBelow lam χ) :
    IsUnitriangularBelow (n • lam) (nsmulBialgHom R Λ n χ) := by
  have hmap : (nsmulBialgHom R Λ n χ).coeff =
      Finsupp.mapDomain (fun x : Λ ↦ n • x) χ.coeff := by
    rw [nsmulBialgHom_def]
    change (mapDomain (nsmulAddMonoidHom n) χ).coeff = _
    rw [coeff_mapDomain]
    rfl
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rw [hmap, Finsupp.mapDomain_apply_of_injective hinj, hχ.1]
  · rw [hmap] at hν
    classical
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hν)
    exact nsmul_le_nsmul_right (hχ.2 μ hμ) n

/-- **Donkin–Steinberg highest-weight character formula**: for `p r : ℕ` such that `(p ^ k) • (·)`
is injective on `Λ` for all `k < r` (for instance when `1 ≤ p` and `Λ` is torsion-free) and digit
characters `digits k` unitriangularly supported below `w k` (`k < r`), the Donkin–Steinberg product
`donkinSteinbergChar p r digits` is unitriangularly supported below
`∑ k ∈ Finset.range r, (p ^ k) • w k`. -/
theorem isUnitriangularBelow_donkinSteinbergChar {R Λ : Type*} [CommSemiring R] [Nontrivial R]
    [AddCommMonoid Λ] [PartialOrder Λ] [IsCancelAdd Λ] [IsOrderedAddMonoid Λ]
    {p r : ℕ} (hinj : ∀ k < r, Function.Injective (fun x : Λ ↦ (p ^ k) • x))
    {w : ℕ → Λ} {digits : ℕ → AddMonoidAlgebra R Λ}
    (hd : ∀ k < r, IsUnitriangularBelow (w k) (digits k)) :
    IsUnitriangularBelow (∑ k ∈ Finset.range r, (p ^ k) • w k)
      (donkinSteinbergChar p r digits) := by
  rw [donkinSteinbergChar_def]
  refine isUnitriangularBelow_prod (Finset.range r) fun k hk ↦ ?_
  have hlt : k < r := Finset.mem_range.mp hk
  exact (hd k hlt).map_nsmulBialgHom (hinj k hlt)

/-- Torsion-free specialization of `isUnitriangularBelow_donkinSteinbergChar`: when `1 ≤ p` and
`[IsAddTorsionFree Λ]` on `[AddCommGroup Λ]`, injectivity of `(p ^ k) • (·)` holds automatically
for every `k`. -/
theorem isUnitriangularBelow_donkinSteinbergChar_of_isAddTorsionFree
    {R Λ : Type*} [CommSemiring R] [Nontrivial R]
    [AddCommGroup Λ] [IsAddTorsionFree Λ] [PartialOrder Λ] [IsOrderedAddMonoid Λ]
    {p : ℕ} (hp : 1 ≤ p) (r : ℕ) {w : ℕ → Λ} {digits : ℕ → AddMonoidAlgebra R Λ}
    (hd : ∀ k < r, IsUnitriangularBelow (w k) (digits k)) :
    IsUnitriangularBelow (∑ k ∈ Finset.range r, (p ^ k) • w k)
      (donkinSteinbergChar p r digits) := by
  refine isUnitriangularBelow_donkinSteinbergChar (fun k _ a b hab ↦ ?_) hd
  have hpk : p ^ k ≠ 0 := by
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    omega
  exact (AddCommute.all a b).nsmul_right_inj hpk |>.mp hab

/-- **Modulo-`p` Frobenius power factorization of `donkinSteinbergChar`**: for any prime `p` and
digit characters `digits : ℕ → AddMonoidAlgebra ℤ Λ`, reducing `donkinSteinbergChar p r digits`
modulo `p` into `AddMonoidAlgebra (ZMod p) Λ` yields the product of `(p ^ k)`-th powers
`∏ k ∈ Finset.range r, (red (digits k)) ^ (p ^ k)`. -/
theorem mapRingHom_zmod_donkinSteinbergChar {Λ : Type*} [AddCommMonoid Λ]
    (p : ℕ) [Fact p.Prime] (r : ℕ) (digits : ℕ → AddMonoidAlgebra ℤ Λ) :
    mapRingHom Λ (Int.castRingHom (ZMod p)) (donkinSteinbergChar p r digits) =
      ∏ k ∈ Finset.range r,
        (mapRingHom Λ (Int.castRingHom (ZMod p)) (digits k)) ^ (p ^ k) := by
  rw [donkinSteinbergChar_def, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [nsmulBialgHom_def]
  exact mapRingHom_zmod_mapDomain_nsmul_eq_pow p k (digits k)

end MultiplicativeClosure

end AddMonoidAlgebra

/-! ### Base-`p` digit Donkin–Steinberg theorem on root-system weight lattices -/

namespace RootPairing.Base

open PaperLib.RepresentationTheory.ModPGeometricSatake

section BasePDigitDonkinSteinberg

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N}

/-- Ring isomorphism `AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ (DominanceWeight b)` induced by
`DominanceWeight.toDominance b`. -/
noncomputable def dominanceCharEquiv (b : P.Base) :
    AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ (DominanceWeight b) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ (DominanceWeight.toDominance b)

theorem dominanceCharEquiv_def (b : P.Base) :
    b.dominanceCharEquiv =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (DominanceWeight.toDominance b) :=
  rfl

@[simp, grind =]
theorem coeff_dominanceCharEquiv (b : P.Base) (χ : AddMonoidAlgebra ℤ M) (lam : M) :
    (b.dominanceCharEquiv χ).coeff (DominanceWeight.toDominance b lam) = χ.coeff lam := by
  rw [dominanceCharEquiv_def, AddMonoidAlgebra.coeff_mapDomainRingEquiv,
    Finsupp.equivMapDomain_apply]
  simp

@[simp, grind =]
theorem coeff_symm_dominanceCharEquiv (b : P.Base)
    (χ : AddMonoidAlgebra ℤ (DominanceWeight b)) (lam : M) :
    (b.dominanceCharEquiv.symm χ).coeff lam =
      χ.coeff (DominanceWeight.toDominance b lam) := by
  rw [← b.coeff_dominanceCharEquiv (b.dominanceCharEquiv.symm χ) lam,
    RingEquiv.apply_symm_apply]

@[simp, grind =]
theorem dominanceCharEquiv_single (b : P.Base) (lam : M) (c : ℤ) :
    b.dominanceCharEquiv (AddMonoidAlgebra.single lam c) =
      AddMonoidAlgebra.single (DominanceWeight.toDominance b lam) c := by
  ext x
  rw [AddMonoidAlgebra.coeff_single, ← DominanceWeight.toDominance_ofDominance b x,
    coeff_dominanceCharEquiv, AddMonoidAlgebra.coeff_single]
  rfl

@[simp, grind =]
theorem symm_dominanceCharEquiv_single (b : P.Base) (x : DominanceWeight b) (c : ℤ) :
    b.dominanceCharEquiv.symm (AddMonoidAlgebra.single x c) =
      AddMonoidAlgebra.single (DominanceWeight.ofDominance b x) c := by
  apply b.dominanceCharEquiv.injective
  rw [RingEquiv.apply_symm_apply, dominanceCharEquiv_single,
    DominanceWeight.toDominance_ofDominance]

/-- `b.dominanceCharEquiv` intertwines `nsmulBialgHom` on `M` and `DominanceWeight b`. -/
theorem dominanceCharEquiv_nsmulBialgHom (b : P.Base) (n : ℕ) (χ : AddMonoidAlgebra ℤ M) :
    b.dominanceCharEquiv (AddMonoidAlgebra.nsmulBialgHom ℤ M n χ) =
      AddMonoidAlgebra.nsmulBialgHom ℤ (DominanceWeight b) n (b.dominanceCharEquiv χ) := by
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single m r =>
    simp only [AddMonoidAlgebra.nsmulBialgHom_single, dominanceCharEquiv_single, map_nsmul]

/-- `b.dominanceCharEquiv` intertwines `donkinSteinbergChar` on `M` and `DominanceWeight b`. -/
theorem dominanceCharEquiv_donkinSteinbergChar (b : P.Base) (p r : ℕ)
    (digits : ℕ → AddMonoidAlgebra ℤ M) :
    b.dominanceCharEquiv (AddMonoidAlgebra.donkinSteinbergChar p r digits) =
      AddMonoidAlgebra.donkinSteinbergChar p r (fun k ↦ b.dominanceCharEquiv (digits k)) := by
  rw [AddMonoidAlgebra.donkinSteinbergChar_def, AddMonoidAlgebra.donkinSteinbergChar_def, map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ b.dominanceCharEquiv_nsmulBialgHom (p ^ k) (digits k)

/-- **Root-cone Donkin–Steinberg digit character theorem**: for `1 ≤ p` on a torsion-free weight
lattice `M` with fundamental weights `ω` dual to the simple coroots and separating points of `M`,
if `pBaseRem b ω p r lam = 0` and `χ : M → AddMonoidAlgebra ℤ M` assigns to each `p`-restricted
weight a character unitriangularly supported below it in `DominanceWeight b`, then the
Donkin–Steinberg product `donkinSteinbergChar p r (fun k ↦ χ (pBaseDigit b ω p k lam))` is
unitriangularly supported below `lam` in `DominanceWeight b`. -/
theorem isUnitriangularBelow_donkinSteinbergChar_pBaseDigit [IsAddTorsionFree M]
    {b : P.Base} {ω : ι → M}
    (hω : (∀ i ∈ b.support, P.coroot' i (ω i) = 1) ∧
      ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.coroot' i (ω j) = 0)
    (hsep : ∀ x : M, (∀ i ∈ b.support, P.coroot' i x = 0) → x = 0)
    {p : ℕ} (hp : 1 ≤ p) (r : ℕ) {lam : M} (hrem : pBaseRem b ω p r lam = 0)
    {χ : M → AddMonoidAlgebra ℤ M}
    (hχ : ∀ μ, IsPRestrictedWeight b p μ →
      AddMonoidAlgebra.IsUnitriangularBelow (DominanceWeight.toDominance b μ)
        (b.dominanceCharEquiv (χ μ))) :
    AddMonoidAlgebra.IsUnitriangularBelow (DominanceWeight.toDominance b lam)
      (b.dominanceCharEquiv
        (AddMonoidAlgebra.donkinSteinbergChar p r (fun k ↦ χ (pBaseDigit b ω p k lam)))) := by
  have hω' : IsDualFundamentalWeights b ω := (isDualFundamentalWeights_iff b ω).mpr hω
  have hlam_eq : DominanceWeight.toDominance b lam =
      ∑ k ∈ Finset.range r, (p ^ k) • DominanceWeight.toDominance b (pBaseDigit b ω p k lam) := by
    have hexp := eq_sum_pBaseDigit_add_pBaseRem hω' hsep p r lam
    rw [hrem, smul_zero, add_zero] at hexp
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.cast_pow, natCast_zsmul, map_nsmul]
  rw [hlam_eq, b.dominanceCharEquiv_donkinSteinbergChar]
  exact AddMonoidAlgebra.isUnitriangularBelow_donkinSteinbergChar_of_isAddTorsionFree hp r
    fun k _ ↦ hχ (pBaseDigit b ω p k lam) (isPRestrictedWeight_pBaseDigit hω' hp k lam)

/-- **Steinberg weight tensor factorization**: for `1 ≤ p` on a torsion-free weight lattice `M` and
any character `χ₁` unitriangularly supported below `(p - 1) • ρ₀` in `DominanceWeight b`, the
constant-digit Donkin–Steinberg product `donkinSteinbergChar p r (fun _ ↦ χ₁)` is unitriangularly
supported below `steinbergWeight p r ρ₀`. -/
theorem isUnitriangularBelow_donkinSteinbergChar_steinbergWeight [IsAddTorsionFree M]
    (b : P.Base) {p : ℕ} (hp : 1 ≤ p) (r : ℕ) (ρ₀ : M) {χ₁ : AddMonoidAlgebra ℤ M}
    (hχ₁ : AddMonoidAlgebra.IsUnitriangularBelow
      (DominanceWeight.toDominance b (((p : ℤ) - 1) • ρ₀)) (b.dominanceCharEquiv χ₁)) :
    AddMonoidAlgebra.IsUnitriangularBelow
      (DominanceWeight.toDominance b (steinbergWeight p r ρ₀))
      (b.dominanceCharEquiv (AddMonoidAlgebra.donkinSteinbergChar p r (fun _ ↦ χ₁))) := by
  have hst : DominanceWeight.toDominance b (steinbergWeight p r ρ₀) =
      ∑ k ∈ Finset.range r,
        (p ^ k) • DominanceWeight.toDominance b (((p : ℤ) - 1) • ρ₀) := by
    rw [steinbergWeight_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.cast_pow, natCast_zsmul, map_nsmul]
  rw [hst, b.dominanceCharEquiv_donkinSteinbergChar]
  exact AddMonoidAlgebra.isUnitriangularBelow_donkinSteinbergChar_of_isAddTorsionFree hp r
    fun _ _ ↦ hχ₁

end BasePDigitDonkinSteinberg

section SLTwoSteinbergCharWitness

/-- Positive and negative root-cone dominance witnesses on `SL₂` (`slTwoBase` on `ℤ`):
`-2` is strictly dominated by `0` (`0 - (-2) = 2 ∈ Q⁺`), whereas `1` is not dominated by `2`
(`2 - 1 = 1 ∉ 2ℕ = Q⁺`), witnessing that root-cone dominance on `ℤ` is strictly finer than the
standard linear order on `ℤ`. -/
theorem slTwo_dominanceLE_witness :
    slTwoBase.DominanceLE (-2 : ℤ) (0 : ℤ) ∧
      ¬ slTwoBase.DominanceLE (0 : ℤ) (-2 : ℤ) ∧
      ¬ slTwoBase.DominanceLE (1 : ℤ) (2 : ℤ) := by
  have hroot_true : slTwoRootPairing.root true = (2 : ℤ) := by
    change pglTwoRootPairing.coroot true = 2
    simp
  refine ⟨?_, ?_, ?_⟩
  · have hpos := slTwoBase.dominanceLE_add_posRoot (-2 : ℤ) ((slTwoBase_isPos_iff true).mpr rfl)
    rw [hroot_true] at hpos
    simpa using hpos.1
  · intro hrev
    have hpos := slTwoBase.dominanceLE_add_posRoot (-2 : ℤ) ((slTwoBase_isPos_iff true).mpr rfl)
    rw [hroot_true] at hpos
    have heq := DominanceLE.antisymm (by simpa using hpos.1) hrev
    omega
  · intro h12
    rw [dominanceLE_iff, TauCeti.mem_posRootCone] at h12
    obtain ⟨f, hf⟩ := h12
    have hsupp : slTwoBase.support = ({true} : Finset Bool) := by
      ext j
      cases j <;> simp [flip_support]
    rw [hsupp, Finset.sum_singleton, hroot_true, nsmul_eq_mul] at hf
    omega

/-- `[Nontrivial]` Donkin–Steinberg character witness on `SL₂` (`M = ℤ`): the `SL₂` Weyl character
`χ₁ = e ^ 1 + e ^ (-1)` is unitriangularly supported below `1` in `DominanceWeight slTwoBase`, its
Donkin–Steinberg square `donkinSteinbergChar 2 2 (fun _ ↦ χ₁)` at `p = 2, r = 2` is unitriangularly
supported below the Steinberg weight `steinbergWeight 2 2 1 = 3`, whereas `e ^ 1 + e ^ 2` fails
unitriangularity below `1`. -/
theorem slTwo_donkinSteinberg_char_witness :
    let χ₁ : AddMonoidAlgebra ℤ ℤ :=
      AddMonoidAlgebra.single (1 : ℤ) 1 + AddMonoidAlgebra.single (-1 : ℤ) 1
    let bad : AddMonoidAlgebra ℤ ℤ :=
      AddMonoidAlgebra.single (1 : ℤ) 1 + AddMonoidAlgebra.single (2 : ℤ) 1
    AddMonoidAlgebra.IsUnitriangularBelow (DominanceWeight.toDominance slTwoBase (1 : ℤ))
        (slTwoBase.dominanceCharEquiv χ₁) ∧
      AddMonoidAlgebra.IsUnitriangularBelow
        (DominanceWeight.toDominance slTwoBase (steinbergWeight 2 2 (1 : ℤ)))
        (slTwoBase.dominanceCharEquiv (AddMonoidAlgebra.donkinSteinbergChar 2 2 (fun _ ↦ χ₁))) ∧
      ¬ AddMonoidAlgebra.IsUnitriangularBelow (DominanceWeight.toDominance slTwoBase (1 : ℤ))
        (slTwoBase.dominanceCharEquiv bad) := by
  dsimp only
  let χ₁ : AddMonoidAlgebra ℤ ℤ :=
    AddMonoidAlgebra.single (1 : ℤ) 1 + AddMonoidAlgebra.single (-1 : ℤ) 1
  let bad : AddMonoidAlgebra ℤ ℤ :=
    AddMonoidAlgebra.single (1 : ℤ) 1 + AddMonoidAlgebra.single (2 : ℤ) 1
  have hχ₁ : AddMonoidAlgebra.IsUnitriangularBelow
      (DominanceWeight.toDominance slTwoBase (1 : ℤ))
      (slTwoBase.dominanceCharEquiv χ₁) := by
    rw [AddMonoidAlgebra.isUnitriangularBelow_iff]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [coeff_dominanceCharEquiv]
      simp [χ₁, AddMonoidAlgebra.coeff_add]
    · rw [← DominanceWeight.toDominance_ofDominance slTwoBase x] at hx ⊢
      rw [DominanceWeight.toDominance_le_toDominance_iff]
      have hne : χ₁.coeff (DominanceWeight.ofDominance slTwoBase x) ≠ 0 := by
        rw [← coeff_dominanceCharEquiv slTwoBase]
        exact Finsupp.mem_support_iff.mp hx
      have hcases : DominanceWeight.ofDominance slTwoBase x = 1 ∨
          DominanceWeight.ofDominance slTwoBase x = -1 := by
        by_contra hnot
        push Not at hnot
        apply hne
        rw [show χ₁ = AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1 from rfl,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hnot.1,
          Finsupp.single_eq_of_ne hnot.2, add_zero]
      rcases hcases with h1 | hm1
      · rw [h1]
        exact slTwoBase.dominanceLE_refl 1
      · rw [hm1]
        have hroot_true : slTwoRootPairing.root true = (2 : ℤ) := by
          change pglTwoRootPairing.coroot true = 2
          simp
        have hpos :=
          slTwoBase.dominanceLE_add_posRoot (-1 : ℤ) ((slTwoBase_isPos_iff true).mpr rfl)
        rw [hroot_true] at hpos
        simpa using hpos.1
  refine ⟨hχ₁, ?_, ?_⟩
  · have h1 : (((2 : ℕ) : ℤ) - 1) • (1 : ℤ) = 1 := by norm_num
    exact slTwoBase.isUnitriangularBelow_donkinSteinbergChar_steinbergWeight (by omega) 2 1
      (by rwa [h1])
  · intro hbad
    have hmem : DominanceWeight.toDominance slTwoBase (2 : ℤ) ∈
        (slTwoBase.dominanceCharEquiv bad).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_dominanceCharEquiv]
      simp [bad, AddMonoidAlgebra.coeff_add]
    have hle := (DominanceWeight.toDominance_le_toDominance_iff slTwoBase 2 1).mp
      (hbad.le_of_mem_support hmem)
    rw [dominanceLE_iff, TauCeti.mem_posRootCone] at hle
    obtain ⟨f, hf⟩ := hle
    have hsupp : slTwoBase.support = ({true} : Finset Bool) := by
      ext j
      cases j <;> simp [flip_support]
    have hroot_true : slTwoRootPairing.root true = (2 : ℤ) := by
      change pglTwoRootPairing.coroot true = 2
      simp
    rw [hsupp, Finset.sum_singleton, hroot_true, nsmul_eq_mul] at hf
    omega

end SLTwoSteinbergCharWitness

end RootPairing.Base
