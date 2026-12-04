module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.FixedSubmodule

/-!
# Foundational Functoriality, Iterate Laws, Direct Sums, Invariant Quotients, and Duality

This module develops foundational functoriality, iterate greatest-common-divisor intersection laws,
binary-product, direct-sum, and finitely supported postcomposition equivalences, invariant-submodule
and quotient left exactness, and algebraic transpose duality for `LinearMap.fixedSubmodule`:
1. **Equalizer and boundary laws**: underlying fixed-point set `coe_fixedSubmodule_eq_fixedPoints`,
   boundary evaluations `fixedSubmodule_id` and `fixedSubmodule_zero`, and uniqueness-of-zero
   characterizations `fixedSubmodule_eq_bot_iff` and `subsingleton_fixedSubmodule_iff`.
2. **Intertwining functoriality and commuting restrictions**: `LinearMap.fixedSubmoduleMap` along
   intertwining linear maps `φ ∘ₗ f = g ∘ₗ φ`, preimage/image formulas for injective intertwiners,
   conjugation transport `LinearEquiv.fixedSubmodule_conj` and
   `LinearEquiv.fixedSubmoduleConjEquiv`, and restrictions `LinearMap.fixedSubmoduleEnd` and
   `LinearEquiv.fixedSubmoduleAut` for commuting endomorphisms and automorphisms.
3. **Iterate monotonicity and Euclidean GCD intersection laws**: divisibility monotonicity
   `fixedSubmodule_pow_le_of_dvd`, the Euclidean GCD intersection law
   `fixedSubmodule_pow_inf_eq_gcd` for arbitrary endomorphisms (and linear automorphisms), and
   coprime iterate invariance `fixedSubmodule_pow_eq_of_pow_eq_one_of_coprime` for periodic maps.
4. **Products, direct sums, finitely supported coordinates, invariant quotients, and transpose
   duals**: binary-product equivalence `fixedSubmoduleProdEquiv`, `DecidableEq`-free equivalences
   `fixedSubmoduleDirectSumEquiv` for `DirectSum.lmap` and `fixedSubmoduleFinsuppMapRangeEquiv` for
   `Finsupp.mapRange.linearMap`, left exactness of `fixedSubmoduleSubtype` and `fixedSubmoduleMkQ`
   on invariant submodules and quotients (with unipotent shear non-surjectivity and coordinate-swap
   witnesses on `ℤ × ℤ`), and transpose annihilator duality
   `fixedSubmodule_dualMap_eq_dualAnnihilator` and `dualCoinvariantEquivFixedSubmoduleDualMap`.

## Main declarations

- `LinearMap.coe_fixedSubmodule_eq_fixedPoints`, `LinearMap.fixedSubmodule_id`,
  `LinearMap.fixedSubmodule_zero`, `LinearMap.fixedSubmodule_eq_bot_iff`,
  `LinearMap.subsingleton_fixedSubmodule_iff`: basic equalizer and boundary characterizations.
- `LinearMap.fixedSubmoduleMap`, `LinearMap.comap_fixedSubmodule_of_injective`,
  `LinearMap.map_fixedSubmodule_of_injective`, `LinearEquiv.fixedSubmodule_conj`,
  `LinearEquiv.fixedSubmoduleConjEquiv`, `LinearMap.fixedSubmoduleEnd`,
  `LinearEquiv.fixedSubmoduleAut`: functoriality, conjugation, and commuting restrictions.
- `LinearMap.fixedSubmodule_pow_le_of_dvd`, `LinearMap.fixedSubmodule_pow_inf_eq_gcd`,
  `LinearMap.fixedSubmodule_pow_inf_eq_of_coprime`, `LinearEquiv.fixedSubmodule_pow_inf_eq_gcd`,
  `LinearMap.fixedSubmodule_pow_eq_of_pow_eq_one_of_coprime`: iterate divisibility and GCD laws.
- `LinearMap.fixedSubmoduleProdEquiv`, `LinearMap.fixedSubmoduleDirectSumEquiv`,
  `LinearMap.fixedSubmoduleFinsuppMapRangeEquiv`, `LinearMap.fixedSubmoduleSubtype`,
  `LinearMap.fixedSubmoduleMkQ`, `LinearMap.exact_fixedSubmoduleSubtype_fixedSubmoduleMkQ`,
  `LinearMap.fixedSubmodule_dualMap_eq_dualAnnihilator`,
  `LinearMap.dualCoinvariantEquivFixedSubmoduleDualMap`: products, direct sums, finitely supported
  coordinates, invariant quotients, and transpose annihilator duality.
- `LinearMap.shearProdInt`, `LinearMap.not_surjective_fixedSubmoduleMkQ_shearProdInt`,
  `LinearMap.fixedSubmodule_prodComm_int_ne_bot`, `LinearMap.fixedSubmodule_prodComm_int_ne_top`:
  integral witnesses.
-/

public section

open scoped DirectSum

namespace LinearMap

/-! ### Basic Equalizer and Boundary Laws -/

section Basic

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The underlying set of `f.fixedSubmodule` coincides with `Function.fixedPoints f`. -/
theorem coe_fixedSubmodule_eq_fixedPoints (f : M →ₗ[R] M) :
    (f.fixedSubmodule : Set M) = Function.fixedPoints f :=
  rfl

/-- The fixed submodule of the identity endomorphism is the whole module `⊤`. -/
theorem fixedSubmodule_id : (LinearMap.id : M →ₗ[R] M).fixedSubmodule = ⊤ := by
  ext x
  simp

/-- The fixed submodule of the zero endomorphism is the zero submodule `⊥`. -/
theorem fixedSubmodule_zero : (0 : M →ₗ[R] M).fixedSubmodule = ⊥ := by
  ext x
  simp [eq_comm]

/-- The fixed submodule `f.fixedSubmodule` equals `⊥` if and only if `0` is the unique fixed point
of `f`. -/
theorem fixedSubmodule_eq_bot_iff {f : M →ₗ[R] M} :
    f.fixedSubmodule = ⊥ ↔ ∀ x, f x = x → x = 0 := by
  simp [Submodule.eq_bot_iff]

/-- The fixed submodule `f.fixedSubmodule` is a subsingleton if and only if `0` is the unique fixed
point of `f`. -/
theorem subsingleton_fixedSubmodule_iff {f : M →ₗ[R] M} :
    Subsingleton ↥f.fixedSubmodule ↔ ∀ x, f x = x → x = 0 := by
  rw [Submodule.subsingleton_iff_eq_bot, fixedSubmodule_eq_bot_iff]

end Basic

/-! ### Intertwining Functoriality and Commuting Restrictions -/

section Intertwine

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- An $R$-linear map $\varphi : M \to N$ intertwining $f$ with $g$ ($\varphi \circ f = g \circ
\varphi$) maps $M^f$ into $N^g$. -/
theorem mapsTo_fixedSubmodule {φ : M →ₗ[R] N} {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) : Set.MapsTo φ f.fixedSubmodule g.fixedSubmodule := by
  intro x hx
  rw [SetLike.mem_coe, mem_fixedSubmodule_iff] at hx ⊢
  calc
    g (φ x) = (g ∘ₗ φ) x := rfl
    _ = (φ ∘ₗ f) x := by rw [← hφ]
    _ = φ x := by rw [comp_apply, hx]

/-- Pushing `f.fixedSubmodule` forward along an intertwiner `φ ∘ₗ f = g ∘ₗ φ` lands inside
`g.fixedSubmodule`. -/
theorem map_fixedSubmodule_le {φ : M →ₗ[R] N} {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) : f.fixedSubmodule.map φ ≤ g.fixedSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  exact mapsTo_fixedSubmodule hφ

/-- Pulling `g.fixedSubmodule` back along an intertwiner `φ ∘ₗ f = g ∘ₗ φ` contains
`f.fixedSubmodule`. -/
theorem le_comap_fixedSubmodule {φ : M →ₗ[R] N} {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) : f.fixedSubmodule ≤ g.fixedSubmodule.comap φ :=
  mapsTo_fixedSubmodule hφ

/-- Restrict an $R$-linear intertwiner $\varphi : M \to N$ satisfying $\varphi \circ f = g \circ
\varphi$ to a linear map $M^f \to N^g$. -/
def fixedSubmoduleMap {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N) (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    f.fixedSubmodule →ₗ[R] g.fixedSubmodule :=
  φ.restrict (mapsTo_fixedSubmodule hφ)

theorem fixedSubmoduleMap_def {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    fixedSubmoduleMap φ hφ = φ.restrict (mapsTo_fixedSubmodule hφ) := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleMap_apply {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (x : f.fixedSubmodule) :
    (fixedSubmoduleMap φ hφ x : N) = φ x := by
  rfl

@[simp]
theorem subtype_comp_fixedSubmoduleMap {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    g.fixedSubmodule.subtype ∘ₗ fixedSubmoduleMap φ hφ = φ ∘ₗ f.fixedSubmodule.subtype := by
  rfl

/-- Restricting the identity intertwiner to `f.fixedSubmodule` yields `LinearMap.id`. -/
@[simp]
theorem fixedSubmoduleMap_id (f : M →ₗ[R] M)
    (h : (LinearMap.id : M →ₗ[R] M) ∘ₗ f = f ∘ₗ LinearMap.id := by simp) :
    fixedSubmoduleMap (LinearMap.id : M →ₗ[R] M) h = LinearMap.id := by
  ext x
  rfl

/-- Restricting a composite of intertwiners equals the composite of their restrictions. -/
theorem fixedSubmoduleMap_comp {f : M →ₗ[R] M} {g : N →ₗ[R] N} {k : P →ₗ[R] P}
    (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N) (hψ : ψ ∘ₗ g = k ∘ₗ ψ) (hφ : φ ∘ₗ f = g ∘ₗ φ)
    (hψφ : (ψ ∘ₗ φ) ∘ₗ f = k ∘ₗ (ψ ∘ₗ φ) := by
      rw [comp_assoc, hφ, ← comp_assoc, hψ, comp_assoc]) :
    fixedSubmoduleMap (ψ ∘ₗ φ) hψφ = fixedSubmoduleMap ψ hψ ∘ₗ fixedSubmoduleMap φ hφ := by
  ext x
  rfl

/-- The kernel of `fixedSubmoduleMap φ hφ` is `(ker φ).comap f.fixedSubmodule.subtype`. -/
theorem ker_fixedSubmoduleMap {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    ker (fixedSubmoduleMap φ hφ) = (ker φ).comap f.fixedSubmodule.subtype := by
  ext x
  simp [Subtype.ext_iff]

/-- `fixedSubmoduleMap φ hφ` is injective if and only if `φ` is injective on `f.fixedSubmodule`. -/
theorem injective_fixedSubmoduleMap_iff {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    Function.Injective (fixedSubmoduleMap φ hφ) ↔
      ∀ ⦃x y : M⦄, x ∈ f.fixedSubmodule → y ∈ f.fixedSubmodule → φ x = φ y → x = y := by
  constructor
  · intro hinj x y hx hy hxy
    exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
  · intro hinj x y hxy
    exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))

/-- For an injective intertwiner `φ : M →ₗ[R] N` with `φ ∘ₗ f = g ∘ₗ φ`, the preimage of
`g.fixedSubmodule` under `φ` equals `f.fixedSubmodule`. -/
theorem comap_fixedSubmodule_of_injective {φ : M →ₗ[R] N} {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hφ_inj : Function.Injective φ) :
    g.fixedSubmodule.comap φ = f.fixedSubmodule := by
  refine le_antisymm ?_ (le_comap_fixedSubmodule hφ)
  intro x hx
  rw [Submodule.mem_comap, mem_fixedSubmodule_iff] at hx
  rw [mem_fixedSubmodule_iff]
  apply hφ_inj
  calc
    φ (f x) = (φ ∘ₗ f) x := rfl
    _ = (g ∘ₗ φ) x := by rw [hφ]
    _ = φ x := hx

/-- For an injective intertwiner `φ : M →ₗ[R] N` with `φ ∘ₗ f = g ∘ₗ φ`, the image of
`f.fixedSubmodule` under `φ` equals `g.fixedSubmodule ⊓ range φ`. -/
theorem map_fixedSubmodule_of_injective {φ : M →ₗ[R] N} {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hφ_inj : Function.Injective φ) :
    f.fixedSubmodule.map φ = g.fixedSubmodule ⊓ range φ := by
  rw [← comap_fixedSubmodule_of_injective hφ hφ_inj, Submodule.map_comap_eq, inf_comm]

/-- Restrict a commuting endomorphism `h : M →ₗ[R] M` (`Commute h f`) to an endomorphism of
`f.fixedSubmodule`. -/
def fixedSubmoduleEnd {f h : M →ₗ[R] M} (hcomm : Commute h f) :
    f.fixedSubmodule →ₗ[R] f.fixedSubmodule :=
  fixedSubmoduleMap h hcomm.eq

theorem fixedSubmoduleEnd_def {f h : M →ₗ[R] M} (hcomm : Commute h f) :
    fixedSubmoduleEnd hcomm = fixedSubmoduleMap h hcomm.eq := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleEnd_apply {f h : M →ₗ[R] M} (hcomm : Commute h f)
    (x : f.fixedSubmodule) :
    (fixedSubmoduleEnd hcomm x : M) = h x := by
  rfl

@[simp]
theorem fixedSubmoduleEnd_id (f : M →ₗ[R] M)
    (hcomm : Commute (LinearMap.id : M →ₗ[R] M) f := Commute.one_left f) :
    fixedSubmoduleEnd hcomm = LinearMap.id :=
  fixedSubmoduleMap_id f hcomm.eq

/-- Restricting the composite of two endomorphisms commuting with `f` equals the composite of
their restrictions to `f.fixedSubmodule`. -/
theorem fixedSubmoduleEnd_comp {f h₁ h₂ : M →ₗ[R] M} (hcomm₁ : Commute h₁ f)
    (hcomm₂ : Commute h₂ f) (hcomm₁₂ : Commute (h₁ ∘ₗ h₂) f := hcomm₁.mul_left hcomm₂) :
    fixedSubmoduleEnd hcomm₁₂ = fixedSubmoduleEnd hcomm₁ ∘ₗ fixedSubmoduleEnd hcomm₂ :=
  fixedSubmoduleMap_comp h₁ h₂ hcomm₁.eq hcomm₂.eq hcomm₁₂.eq

end Intertwine

end LinearMap

namespace LinearEquiv

section Conj

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Conjugating an endomorphism `f` by `e : M ≃ₗ[R] N` transports its fixed submodule via `map e`.
-/
theorem fixedSubmodule_conj (e : M ≃ₗ[R] N) (f : M →ₗ[R] M) :
    (e.conj f).fixedSubmodule = f.fixedSubmodule.map e.toLinearMap := by
  symm
  refine e.map_fixedSubmodule ?_
  ext x
  simp [conj_apply]

/-- Canonical $R$-linear equivalence $M^f \simeq_R N^{e \circ f \circ e^{-1}}$ induced by
conjugation along $e : M \simeq_R N$. -/
def fixedSubmoduleConjEquiv (e : M ≃ₗ[R] N) (f : M →ₗ[R] M) :
    f.fixedSubmodule ≃ₗ[R] (e.conj f).fixedSubmodule :=
  e.fixedSubmoduleCongr (g := e.conj f) (by ext x; simp [conj_apply])

theorem fixedSubmoduleConjEquiv_def (e : M ≃ₗ[R] N) (f : M →ₗ[R] M) :
    e.fixedSubmoduleConjEquiv f =
      e.fixedSubmoduleCongr (g := e.conj f) (by ext x; simp [conj_apply]) := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleConjEquiv_apply (e : M ≃ₗ[R] N) (f : M →ₗ[R] M)
    (x : f.fixedSubmodule) :
    (e.fixedSubmoduleConjEquiv f x : N) = e x :=
  e.fixedSubmoduleCongr_apply _ x

@[simp, grind =]
theorem coe_fixedSubmoduleConjEquiv_symm_apply (e : M ≃ₗ[R] N) (f : M →ₗ[R] M)
    (y : (e.conj f).fixedSubmodule) :
    ((e.fixedSubmoduleConjEquiv f).symm y : M) = e.symm y :=
  e.fixedSubmoduleCongr_symm_apply _ y

end Conj

section Aut

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Restrict an $R$-linear automorphism $u : M \simeq_R M$ commuting with $f : M \to M$ to an
$R$-linear automorphism of $M^f$. -/
def fixedSubmoduleAut {f : M →ₗ[R] M} (u : M ≃ₗ[R] M) (hcomm : Commute u.toLinearMap f) :
    f.fixedSubmodule ≃ₗ[R] f.fixedSubmodule :=
  u.fixedSubmoduleCongr hcomm.eq

theorem fixedSubmoduleAut_def {f : M →ₗ[R] M} (u : M ≃ₗ[R] M) (hcomm : Commute u.toLinearMap f) :
    u.fixedSubmoduleAut hcomm = u.fixedSubmoduleCongr hcomm.eq := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleAut_apply {f : M →ₗ[R] M} (u : M ≃ₗ[R] M)
    (hcomm : Commute u.toLinearMap f) (x : f.fixedSubmodule) :
    (u.fixedSubmoduleAut hcomm x : M) = u x :=
  u.fixedSubmoduleCongr_apply hcomm.eq x

@[simp, grind =]
theorem coe_fixedSubmoduleAut_symm_apply {f : M →ₗ[R] M} (u : M ≃ₗ[R] M)
    (hcomm : Commute u.toLinearMap f) (x : f.fixedSubmodule) :
    ((u.fixedSubmoduleAut hcomm).symm x : M) = u.symm x :=
  u.fixedSubmoduleCongr_symm_apply hcomm.eq x

private theorem commute_symm_toLinearMap {f : M →ₗ[R] M} (u : M ≃ₗ[R] M)
    (hcomm : Commute u.toLinearMap f) :
    Commute u.symm.toLinearMap f := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  ext x
  apply u.injective
  simpa using (LinearMap.congr_fun hcomm.eq (u.symm x)).symm

@[simp]
theorem fixedSubmoduleAut_refl (f : M →ₗ[R] M)
    (hcomm : Commute (LinearEquiv.refl R M).toLinearMap f := Commute.one_left f) :
    (LinearEquiv.refl R M).fixedSubmoduleAut hcomm = LinearEquiv.refl R f.fixedSubmodule := by
  ext x
  simp

/-- Composition of commuting automorphisms restricts to composition of their fixed-submodule
automorphisms. -/
theorem fixedSubmoduleAut_trans {f : M →ₗ[R] M} (u v : M ≃ₗ[R] M)
    (hu : Commute u.toLinearMap f) (hv : Commute v.toLinearMap f)
    (huv : Commute (u.trans v).toLinearMap f := hv.mul_left hu) :
    (u.trans v).fixedSubmoduleAut huv =
      (u.fixedSubmoduleAut hu).trans (v.fixedSubmoduleAut hv) := by
  ext x
  simp

/-- The inverse of `u.fixedSubmoduleAut hcomm` is `u.symm.fixedSubmoduleAut`. -/
theorem fixedSubmoduleAut_symm {f : M →ₗ[R] M} (u : M ≃ₗ[R] M)
    (hcomm : Commute u.toLinearMap f) :
    (u.fixedSubmoduleAut hcomm).symm =
      u.symm.fixedSubmoduleAut (by exact commute_symm_toLinearMap u hcomm) := by
  ext x
  simp

end Aut

end LinearEquiv

namespace LinearMap

/-! ### Iterate Monotonicity and Euclidean GCD Intersection Laws -/

section Iterates

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- If `m ∣ n`, every vector fixed by `f ^ m` is fixed by `f ^ n`. -/
theorem fixedSubmodule_pow_le_of_dvd (f : M →ₗ[R] M) {m n : ℕ} (h : m ∣ n) :
    (f ^ m).fixedSubmodule ≤ (f ^ n).fixedSubmodule := by
  rcases h with ⟨q, rfl⟩
  intro x hx
  rw [pow_mul]
  exact pow_apply_of_mem_fixedSubmodule (f ^ m) hx q

/-- Every vector fixed by `f` is fixed by `f ^ n` for all `n : ℕ`. -/
theorem le_fixedSubmodule_pow (f : M →ₗ[R] M) (n : ℕ) :
    f.fixedSubmodule ≤ (f ^ n).fixedSubmodule := by
  simpa using fixedSubmodule_pow_le_of_dvd f (one_dvd n)

/-- **Euclidean GCD intersection law for iterates of an endomorphism**: for any $R$-linear
endomorphism $f : M \to M$ and all $m, n \in \mathbb{N}$,
$M^{f^m} \cap M^{f^n} = M^{f^{\gcd(m, n)}}$. -/
theorem fixedSubmodule_pow_inf_eq_gcd (f : M →ₗ[R] M) (m n : ℕ) :
    (f ^ m).fixedSubmodule ⊓ (f ^ n).fixedSubmodule = (f ^ m.gcd n).fixedSubmodule := by
  refine le_antisymm ?_ (le_inf (fixedSubmodule_pow_le_of_dvd f (Nat.gcd_dvd_left m n))
    (fixedSubmodule_pow_le_of_dvd f (Nat.gcd_dvd_right m n)))
  intro x hx
  rw [Submodule.mem_inf, mem_fixedSubmodule_iff, mem_fixedSubmodule_iff,
    pow_apply_eq_iterate, pow_apply_eq_iterate] at hx
  rw [mem_fixedSubmodule_iff, pow_apply_eq_iterate]
  exact Function.IsPeriodicPt.gcd hx.1 hx.2

/-- If `m.Coprime n`, then for any endomorphism `f : M →ₗ[R] M`,
`(f ^ m).fixedSubmodule ⊓ (f ^ n).fixedSubmodule = f.fixedSubmodule`. -/
theorem fixedSubmodule_pow_inf_eq_of_coprime (f : M →ₗ[R] M) {m n : ℕ} (hmn : m.Coprime n) :
    (f ^ m).fixedSubmodule ⊓ (f ^ n).fixedSubmodule = f.fixedSubmodule := by
  rw [fixedSubmodule_pow_inf_eq_gcd f m n, hmn.gcd_eq_one, pow_one]

/-- If `f ^ r = 1` and `k.Coprime r` (including `r = 0`, where `k = 1`), then
`(f ^ k).fixedSubmodule = f.fixedSubmodule`. -/
theorem fixedSubmodule_pow_eq_of_pow_eq_one_of_coprime {f : M →ₗ[R] M} {k r : ℕ}
    (hf : f ^ r = 1) (hkr : k.Coprime r) :
    (f ^ k).fixedSubmodule = f.fixedSubmodule := by
  have htop : (f ^ r).fixedSubmodule = ⊤ := by
    rw [hf, Module.End.one_eq_id, fixedSubmodule_id]
  rw [← inf_top_eq (f ^ k).fixedSubmodule, ← htop, fixedSubmodule_pow_inf_eq_of_coprime f hkr]

end Iterates

end LinearMap

namespace LinearEquiv

/-- For every $R$-linear automorphism $e : M \simeq_R M$ and all $m, n \in \mathbb{N}$,
$M^{e^m} \cap M^{e^n} = M^{e^{\gcd(m, n)}}$. -/
theorem fixedSubmodule_pow_inf_eq_gcd {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M) (m n : ℕ) :
    ((e ^ m).toLinearMap).fixedSubmodule ⊓ ((e ^ n).toLinearMap).fixedSubmodule =
      ((e ^ m.gcd n).toLinearMap).fixedSubmodule := by
  have hpow : ∀ k : ℕ, (e ^ k).toLinearMap = e.toLinearMap ^ k := fun k ↦ by
    ext x
    rw [coe_toLinearMap, FunLike.coe_pow_eq_iterate, pow_apply_eq_iterate,
      coe_toLinearMap]
  rw [hpow m, hpow n, hpow (m.gcd n)]
  exact LinearMap.fixedSubmodule_pow_inf_eq_gcd e.toLinearMap m n

end LinearEquiv

namespace LinearMap

/-! ### Products, Direct Sums, and Finitely Supported Coordinate Modules -/

section Prod

variable {S U V : Type*} [Semiring S] [AddCommMonoid U] [AddCommMonoid V]
  [Module S U] [Module S V]

/-- Canonical `S`-linear equivalence `(f.prodMap g).fixedSubmodule ≃ₗ[S]
f.fixedSubmodule × g.fixedSubmodule` on binary products. -/
def fixedSubmoduleProdEquiv (f : U →ₗ[S] U) (g : V →ₗ[S] V) :
    (f.prodMap g).fixedSubmodule ≃ₗ[S] f.fixedSubmodule × g.fixedSubmodule :=
  (LinearEquiv.ofEq _ _ (fixedSubmodule_prodMap f g)).trans
    (Submodule.prodEquiv f.fixedSubmodule g.fixedSubmodule)

theorem fixedSubmoduleProdEquiv_def (f : U →ₗ[S] U) (g : V →ₗ[S] V) :
    fixedSubmoduleProdEquiv f g =
      (LinearEquiv.ofEq _ _ (fixedSubmodule_prodMap f g)).trans
        (Submodule.prodEquiv f.fixedSubmodule g.fixedSubmodule) := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleProdEquiv_apply_fst (f : U →ₗ[S] U) (g : V →ₗ[S] V)
    (x : (f.prodMap g).fixedSubmodule) :
    ((fixedSubmoduleProdEquiv f g x).1 : U) = x.1.1 := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleProdEquiv_apply_snd (f : U →ₗ[S] U) (g : V →ₗ[S] V)
    (x : (f.prodMap g).fixedSubmodule) :
    ((fixedSubmoduleProdEquiv f g x).2 : V) = x.1.2 := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleProdEquiv_symm_apply (f : U →ₗ[S] U) (g : V →ₗ[S] V)
    (uv : f.fixedSubmodule × g.fixedSubmodule) :
    ((fixedSubmoduleProdEquiv f g).symm uv : U × V) = ((uv.1 : U), (uv.2 : V)) := by
  rfl

end Prod

section DirectSumAndFinsupp

variable {R ι : Type*} [Semiring R]

section DirectSum

variable {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- An element of `⨁ i, M i` is fixed by `DirectSum.lmap g` if and only if each coordinate `i` is
fixed by `g i`. -/
theorem mem_fixedSubmodule_directSum_iff (g : ∀ i, M i →ₗ[R] M i) (x : ⨁ i, M i) :
    x ∈ (DirectSum.lmap g).fixedSubmodule ↔ ∀ i, g i (x i) = x i := by
  rw [mem_fixedSubmodule_iff, DirectSum.ext_iff]
  simp

private def fixedSubmoduleDirectSumToFun (g : ∀ i, M i →ₗ[R] M i)
    (x : (DirectSum.lmap g).fixedSubmodule) : ⨁ i, (g i).fixedSubmodule :=
  ⟨fun i ↦ ⟨(x : ⨁ j, M j) i, (mem_fixedSubmodule_directSum_iff g x.1).mp x.2 i⟩,
    (x : ⨁ j, M j).support'.map fun s ↦
      ⟨s.1, fun i ↦ (s.2 i).imp_right fun h0 ↦ Subtype.ext h0⟩⟩

/-- Canonical constructive $R$-linear isomorphism
$\bigl(\bigoplus_{i \in \iota} M_i\bigr)^{\bigoplus_i g_i} \simeq_R
\bigoplus_{i \in \iota} M_i^{g_i}$ requiring no decidable equality or finiteness on $\iota$. -/
def fixedSubmoduleDirectSumEquiv (g : ∀ i, M i →ₗ[R] M i) :
    (DirectSum.lmap g).fixedSubmodule ≃ₗ[R] ⨁ i, (g i).fixedSubmodule where
  toFun := fixedSubmoduleDirectSumToFun g
  invFun y := ⟨DirectSum.lmap (fun i ↦ (g i).fixedSubmodule.subtype) y,
    (mem_fixedSubmodule_directSum_iff g _).mpr fun i ↦ by
      rw [DirectSum.lmap_apply, Submodule.coe_subtype]
      exact (y i).2⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    rfl
  right_inv y := by
    ext i
    rfl
  map_add' x y := by
    ext i
    rfl
  map_smul' r x := by
    ext i
    rfl

theorem fixedSubmoduleDirectSumEquiv_def (g : ∀ i, M i →ₗ[R] M i)
    (x : (DirectSum.lmap g).fixedSubmodule) (i : ι) :
    fixedSubmoduleDirectSumEquiv g x i =
      ⟨(x : ⨁ j, M j) i, (mem_fixedSubmodule_directSum_iff g x.1).mp x.2 i⟩ := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleDirectSumEquiv_apply (g : ∀ i, M i →ₗ[R] M i)
    (x : (DirectSum.lmap g).fixedSubmodule) (i : ι) :
    ((fixedSubmoduleDirectSumEquiv g x i : (g i).fixedSubmodule) : M i) = (x : ⨁ j, M j) i := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleDirectSumEquiv_symm_apply (g : ∀ i, M i →ₗ[R] M i)
    (y : ⨁ i, (g i).fixedSubmodule) :
    ((fixedSubmoduleDirectSumEquiv g).symm y : ⨁ i, M i) =
      DirectSum.lmap (fun i ↦ (g i).fixedSubmodule.subtype) y := by
  rfl

end DirectSum

section Finsupp

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- A finitely supported function `w : ι →₀ M` is fixed by postcomposition
`Finsupp.mapRange.linearMap f` if and only if `f (w i) = w i` for every `i : ι`. -/
theorem mem_fixedSubmodule_mapRange_iff (f : M →ₗ[R] M) (w : ι →₀ M) :
    w ∈ (Finsupp.mapRange.linearMap f : (ι →₀ M) →ₗ[R] (ι →₀ M)).fixedSubmodule ↔
      ∀ i, f (w i) = w i := by
  rw [mem_fixedSubmodule_iff, Finsupp.ext_iff]
  simp

/-- Canonical $R$-linear isomorphism $(\iota \to_0 M)^{f_*} \simeq_R (\iota \to_0 M^f)$ for
postcomposition by $f : M \to M$, requiring no decidable equality or finiteness on $\iota$. -/
noncomputable def fixedSubmoduleFinsuppMapRangeEquiv (f : M →ₗ[R] M) :
    (Finsupp.mapRange.linearMap f : (ι →₀ M) →ₗ[R] (ι →₀ M)).fixedSubmodule ≃ₗ[R]
      (ι →₀ f.fixedSubmodule) where
  toFun w := Finsupp.onFinset w.1.support
    (fun i ↦ ⟨w.1 i, (mem_fixedSubmodule_mapRange_iff f w.1).mp w.2 i⟩)
    (fun i hi ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hi (Subtype.ext h0))
  invFun u := ⟨Finsupp.mapRange.linearMap f.fixedSubmodule.subtype u,
    (mem_fixedSubmodule_mapRange_iff f _).mpr fun i ↦ by
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Submodule.coe_subtype]
      exact (u i).2⟩
  left_inv w := by
    apply Subtype.ext
    ext i
    rfl
  right_inv u := by
    ext i
    rfl
  map_add' w₁ w₂ := by
    ext i
    rfl
  map_smul' r w := by
    ext i
    rfl

theorem fixedSubmoduleFinsuppMapRangeEquiv_def (f : M →ₗ[R] M)
    (w : (Finsupp.mapRange.linearMap f : (ι →₀ M) →ₗ[R] (ι →₀ M)).fixedSubmodule) (i : ι) :
    fixedSubmoduleFinsuppMapRangeEquiv (ι := ι) f w i =
      ⟨w.1 i, (mem_fixedSubmodule_mapRange_iff f w.1).mp w.2 i⟩ := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleFinsuppMapRangeEquiv_apply (f : M →ₗ[R] M)
    (w : (Finsupp.mapRange.linearMap f : (ι →₀ M) →ₗ[R] (ι →₀ M)).fixedSubmodule) (i : ι) :
    ((fixedSubmoduleFinsuppMapRangeEquiv (ι := ι) f w i : f.fixedSubmodule) : M) = w.1 i := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleFinsuppMapRangeEquiv_symm_apply (f : M →ₗ[R] M)
    (u : ι →₀ f.fixedSubmodule) :
    ((fixedSubmoduleFinsuppMapRangeEquiv (ι := ι) f).symm u : ι →₀ M) =
      Finsupp.mapRange.linearMap f.fixedSubmodule.subtype u := by
  rfl

end Finsupp

end DirectSumAndFinsupp

/-! ### Invariant Submodules and Left Exactness on Quotients -/

section InvariantQuotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (f : M →ₗ[R] M) (p : Submodule R M)

/-- Canonical inclusion of the fixed submodule of the restriction `f.restrict hp` into
`f.fixedSubmodule`. -/
def fixedSubmoduleSubtype (hp : ∀ x ∈ p, f x ∈ p) :
    (f.restrict hp).fixedSubmodule →ₗ[R] f.fixedSubmodule :=
  fixedSubmoduleMap p.subtype (by ext x; rfl)

theorem fixedSubmoduleSubtype_def (hp : ∀ x ∈ p, f x ∈ p) :
    f.fixedSubmoduleSubtype p hp = fixedSubmoduleMap p.subtype (by ext x; rfl) := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleSubtype_apply (hp : ∀ x ∈ p, f x ∈ p)
    (x : (f.restrict hp).fixedSubmodule) :
    (f.fixedSubmoduleSubtype p hp x : M) = (x : p) := by
  rfl

/-- Canonical pushforward `f.fixedSubmodule →ₗ[R] (p.mapQ p f hp).fixedSubmodule` along `p.mkQ`. -/
def fixedSubmoduleMkQ (hp : ∀ x ∈ p, f x ∈ p) :
    f.fixedSubmodule →ₗ[R] (p.mapQ p f hp).fixedSubmodule :=
  fixedSubmoduleMap p.mkQ (Submodule.mapQ_mkQ p p f (h := hp)).symm

theorem fixedSubmoduleMkQ_def (hp : ∀ x ∈ p, f x ∈ p) :
    f.fixedSubmoduleMkQ p hp =
      fixedSubmoduleMap p.mkQ (Submodule.mapQ_mkQ p p f (h := hp)).symm := by
  rfl

@[simp, grind =]
theorem coe_fixedSubmoduleMkQ_apply (hp : ∀ x ∈ p, f x ∈ p) (x : f.fixedSubmodule) :
    (f.fixedSubmoduleMkQ p hp x : M ⧸ p) = p.mkQ x := by
  rfl

/-- The fixed-submodule inclusion `fixedSubmoduleSubtype` of an invariant submodule is injective.
-/
theorem injective_fixedSubmoduleSubtype (hp : ∀ x ∈ p, f x ∈ p) :
    Function.Injective (f.fixedSubmoduleSubtype p hp) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  simpa only [coe_fixedSubmoduleSubtype_apply] using congrArg Subtype.val hxy

/-- **Left exactness of fixed submodules on invariant quotients**: the sequence
`0 → (f.restrict hp).fixedSubmodule → f.fixedSubmodule → (p.mapQ p f hp).fixedSubmodule` is exact
at `f.fixedSubmodule`. -/
theorem exact_fixedSubmoduleSubtype_fixedSubmoduleMkQ (hp : ∀ x ∈ p, f x ∈ p) :
    Function.Exact (f.fixedSubmoduleSubtype p hp) (f.fixedSubmoduleMkQ p hp) := by
  intro x
  rw [Set.mem_range]
  constructor
  · intro hx
    have hxp : (x : M) ∈ p := by
      rw [← Submodule.ker_mkQ p, mem_ker]
      exact congrArg Subtype.val hx
    refine ⟨⟨⟨x.1, hxp⟩, ?_⟩, Subtype.ext rfl⟩
    rw [mem_fixedSubmodule_iff]
    exact Subtype.ext x.2
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    rw [coe_fixedSubmoduleMkQ_apply, ZeroMemClass.coe_zero, ← mem_ker, Submodule.ker_mkQ]
    exact y.1.2

/-- Submodule-equality form of left exactness: `ker (f.fixedSubmoduleMkQ p hp) =
range (f.fixedSubmoduleSubtype p hp)`. -/
theorem ker_fixedSubmoduleMkQ_eq_range_fixedSubmoduleSubtype (hp : ∀ x ∈ p, f x ∈ p) :
    ker (f.fixedSubmoduleMkQ p hp) = range (f.fixedSubmoduleSubtype p hp) :=
  (f.exact_fixedSubmoduleSubtype_fixedSubmoduleMkQ p hp).linearMap_ker_eq

/-- A coset `Submodule.Quotient.mk x` belongs to `(p.mapQ p f hp).fixedSubmodule` if and only if
the coboundary `f x - x` lies in `p`. -/
theorem mk_mem_fixedSubmodule_mapQ_iff (hp : ∀ x ∈ p, f x ∈ p) (x : M) :
    Submodule.Quotient.mk x ∈ (p.mapQ p f hp).fixedSubmodule ↔ f x - x ∈ p := by
  rw [mem_fixedSubmodule_iff, Submodule.mapQ_apply, Submodule.Quotient.eq]

/-- A coset `Submodule.Quotient.mk x` lies in the image of `f.fixedSubmoduleMkQ p hp` (after
forgetting the target subtype) if and only if `f x - x = f y - y` for some `y ∈ p`. -/
theorem mk_mem_range_fixedSubmoduleMkQ_iff (hp : ∀ x ∈ p, f x ∈ p) (x : M) :
    (∃ z : f.fixedSubmodule, (f.fixedSubmoduleMkQ p hp z : M ⧸ p) = Submodule.Quotient.mk x) ↔
      ∃ y ∈ p, f x - x = f y - y := by
  constructor
  · rintro ⟨z, hz⟩
    have hzx : (z : M) - x ∈ p :=
      (Submodule.Quotient.eq p).mp hz
    refine ⟨x - z.1, by simpa using p.neg_mem hzx, ?_⟩
    have hfix : f z.1 = z.1 := z.2
    rw [map_sub, hfix]
    abel
  · rintro ⟨y, hyp, hxy⟩
    have hfix : x - y ∈ f.fixedSubmodule := by
      rw [mem_fixedSubmodule_iff, map_sub, sub_eq_iff_eq_add]
      have hfx : f x = f y - y + x := eq_add_of_sub_eq hxy
      rw [hfx]
      abel
    refine ⟨⟨x - y, hfix⟩, ?_⟩
    rw [coe_fixedSubmoduleMkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      sub_sub_cancel_left]
    exact p.neg_mem hyp

end InvariantQuotient

/-! ### Transpose Fixed Submodule and Coinvariant Duality -/

section Dual

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The fixed submodule of the algebraic transpose `f.dualMap : Module.Dual R M →ₗ[R]
Module.Dual R M` equals the dual annihilator `(range (f - id)).dualAnnihilator` of the coboundary
image. -/
theorem fixedSubmodule_dualMap_eq_dualAnnihilator (f : M →ₗ[R] M) :
    f.dualMap.fixedSubmodule = (range (f - LinearMap.id)).dualAnnihilator := by
  have hsub : f.dualMap - LinearMap.id = (f - LinearMap.id).dualMap := by
    ext φ x
    simp
  rw [fixedSubmodule_eq_ker, hsub, ker_dualMap_eq_dualAnnihilator_range]

/-- Canonical $R$-linear isomorphism $(M / \mathrm{im}(f - \mathrm{id}_M))^* \simeq_R (M^*)^{f^*}$
identifying linear functionals on the coinvariant quotient with fixed functionals of the algebraic
transpose `f.dualMap`. -/
def dualCoinvariantEquivFixedSubmoduleDualMap (f : M →ₗ[R] M) :
    Module.Dual R (M ⧸ range (f - LinearMap.id)) ≃ₗ[R] f.dualMap.fixedSubmodule :=
  (range (f - LinearMap.id)).dualQuotEquivDualAnnihilator.trans
    (LinearEquiv.ofEq _ _ (fixedSubmodule_dualMap_eq_dualAnnihilator f).symm)

theorem dualCoinvariantEquivFixedSubmoduleDualMap_def (f : M →ₗ[R] M) :
    dualCoinvariantEquivFixedSubmoduleDualMap f =
      (range (f - LinearMap.id)).dualQuotEquivDualAnnihilator.trans
        (LinearEquiv.ofEq _ _ (fixedSubmodule_dualMap_eq_dualAnnihilator f).symm) := by
  rfl

@[simp, grind =]
theorem coe_dualCoinvariantEquivFixedSubmoduleDualMap_apply (f : M →ₗ[R] M)
    (ψ : Module.Dual R (M ⧸ range (f - LinearMap.id))) :
    (dualCoinvariantEquivFixedSubmoduleDualMap f ψ : Module.Dual R M) =
      ψ ∘ₗ (range (f - LinearMap.id)).mkQ := by
  rfl

@[simp, grind =]
theorem dualCoinvariantEquivFixedSubmoduleDualMap_symm_apply_mk (f : M →ₗ[R] M)
    (φ : f.dualMap.fixedSubmodule) (x : M) :
    (dualCoinvariantEquivFixedSubmoduleDualMap f).symm φ (Submodule.Quotient.mk x) =
      (φ : Module.Dual R M) x := by
  rfl

end Dual

/-! ### Non-Vacuity Witnesses on `ℤ × ℤ` -/

section Witnesses

/-- Unipotent shear endomorphism `T(x₁, x₂) = (x₁ + x₂, x₂)` on `ℤ × ℤ`. -/
def shearProdInt : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)

theorem shearProdInt_def :
    shearProdInt = (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ) := by
  rfl

@[simp, grind =]
theorem shearProdInt_apply (x : ℤ × ℤ) :
    shearProdInt x = (x.1 + x.2, x.2) := by
  rfl

/-- The first-coordinate axis `ker (snd ℤ ℤ ℤ)` is invariant under `shearProdInt`. -/
theorem shearProdInt_mem_ker_snd {x : ℤ × ℤ} (hx : x ∈ ker (LinearMap.snd ℤ ℤ ℤ)) :
    shearProdInt x ∈ ker (LinearMap.snd ℤ ℤ ℤ) :=
  hx

/-- On the shear plane `ℤ × ℤ` modulo `P = ℤ × {0}`, the induced quotient fixed-point map
`fixedSubmoduleMkQ` is **not** surjective: `(0, 1) + P` is fixed in the quotient, yet
`fixedSubmoduleMkQ` is zero. -/
theorem not_surjective_fixedSubmoduleMkQ_shearProdInt :
    ¬ Function.Surjective
      (shearProdInt.fixedSubmoduleMkQ (ker (LinearMap.snd ℤ ℤ ℤ))
        fun _ hx ↦ shearProdInt_mem_ker_snd hx) := by
  set p := ker (LinearMap.snd ℤ ℤ ℤ)
  intro hsurj
  have hmem : Submodule.Quotient.mk (p := p) (0, 1) ∈
      (p.mapQ p shearProdInt fun _ hx ↦ shearProdInt_mem_ker_snd hx).fixedSubmodule := by
    rw [mk_mem_fixedSubmodule_mapQ_iff]
    simp [p]
  obtain ⟨z, hz⟩ := hsurj ⟨Submodule.Quotient.mk (0, 1), hmem⟩
  have hz2 : z.1.2 = 0 := by
    have hfix := congrArg Prod.fst (mem_fixedSubmodule_iff.mp z.2)
    change z.1.1 + z.1.2 = z.1.1 at hfix
    omega
  have hzp : z.1 ∈ p := by simpa [p] using hz2
  have hz0 : (shearProdInt.fixedSubmoduleMkQ p (fun _ hx ↦ shearProdInt_mem_ker_snd hx) z :
      (ℤ × ℤ) ⧸ p) = 0 := by
    rw [coe_fixedSubmoduleMkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hzp
  have hmk0 : Submodule.Quotient.mk (p := p) ((0, 1) : ℤ × ℤ) = 0 := by
    rw [← hz0, hz]
  rw [Submodule.Quotient.mk_eq_zero] at hmk0
  simp [p] at hmk0

/-- The fixed submodule of the coordinate swap `LinearEquiv.prodComm ℤ ℤ ℤ` on `ℤ × ℤ` is nonzero.
-/
theorem fixedSubmodule_prodComm_int_ne_bot :
    (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap.fixedSubmodule ≠ ⊥ := by
  rw [ne_eq, fixedSubmodule_eq_bot_iff]
  push Not
  exact ⟨(1, 1), rfl, by decide⟩

/-- The fixed submodule of the coordinate swap `LinearEquiv.prodComm ℤ ℤ ℤ` on `ℤ × ℤ` is a proper
submodule (`≠ ⊤`). -/
theorem fixedSubmodule_prodComm_int_ne_top :
    (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap.fixedSubmodule ≠ ⊤ := by
  rw [ne_eq, fixedSubmodule_eq_top_iff, LinearMap.ext_iff]
  push Not
  refine ⟨(1, 0), ?_⟩
  decide

end Witnesses

end LinearMap
