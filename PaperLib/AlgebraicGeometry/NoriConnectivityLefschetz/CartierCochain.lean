/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.EtaleCartier
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AffineCartier
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Ring

/-!
# Local Čech–de Rham Cochain Algebra and Antisymmetrized Cartier Maps

This module constructs the algebraic local Čech–de Rham differential graded algebra and the
antisymmetrized `a`-fold cup-product maps `psiAlt` (`(1/a!) Alt(ψ^⋆a)`) used to glue local affine
Frobenius-lift splittings `(φ_u, h_{u,v})` into the global Deligne–Illusie quasi-isomorphism for
`a < p`:

1. Explicit diamond-free functoriality `extAlgHom` and `extFormHom` of `ExteriorAlgebra B Ω[B⁄R]`
   and `⋀[B]^a Ω[B⁄R]` along arbitrary `R`-algebra homomorphisms `f : B →ₐ[R] C`.
2. Non-dependent local Čech–de Rham cochains `LocalCochain S (ExteriorAlgebra B Ω[B⁄k])` with the
   graded Alexander–Whitney cup product `localCup`, differentials `localDH`, `localDV`,
   `localDTot = localDH + localDV`, and total graded Leibniz rule `localDTot_cup`.
3. The local degree-1 cocycle `psiOne`, its `a`-fold cup product `psiProd`, and the
   antisymmetrized `B'`-linear map `psiAlt : ⋀[B']^a Ω[B'⁄k] →ₗ[B'] LocalCochain`, proving
   `localDTot_psiAlt`, degree bounds, `psiAlt_zero_eq_exteriorWedgeMap`, and functoriality
   `extAlgHom_psiAlt`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.NoriConnectivityLefschetz

namespace CechCartier

universe u

/-! ### 1. Explicit Functoriality of Exterior Algebra and Differential Forms -/

section ExplicitFunctoriality

variable {R B C D : Type*} [CommRing R] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R B] [Algebra R C] [Algebra R D]

/-- Ring homomorphism `ExteriorAlgebra B Ω[B⁄R] →+* ExteriorAlgebra C Ω[C⁄R]` induced by an
explicit `R`-algebra homomorphism `f : B →ₐ[R] C`, avoiding global `Algebra B C` diamonds. -/
noncomputable def extAlgHom (f : B →ₐ[R] C) :
    ExteriorAlgebra B Ω[B⁄R] →+* ExteriorAlgebra C Ω[C⁄R] :=
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  (exteriorAlgMap R B (C := C)).toRingHom

@[simp]
lemma extAlgHom_algebraMap (f : B →ₐ[R] C) (b : B) :
    extAlgHom f (algebraMap B (ExteriorAlgebra B Ω[B⁄R]) b) =
      algebraMap C (ExteriorAlgebra C Ω[C⁄R]) (f b) := by
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact exteriorAlgMap_algebraMap R B b

@[simp]
lemma extAlgHom_ι (f : B →ₐ[R] C) (ω : Ω[B⁄R]) :
    extAlgHom f (ExteriorAlgebra.ι B ω) = ExteriorAlgebra.ι C (kaehlerMapAlgHom f ω) := by
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact exteriorAlgMap_ι R B ω

lemma extAlgHom_smul (f : B →ₐ[R] C) (b : B) (x : ExteriorAlgebra B Ω[B⁄R]) :
    extAlgHom f (b • x) = f b • extAlgHom f x := by
  rw [Algebra.smul_def, map_mul, extAlgHom_algebraMap, ← Algebra.smul_def]

lemma extAlgHom_parity (f : B →ₐ[R] C) (x : ExteriorAlgebra B Ω[B⁄R]) :
    extAlgHom f (exteriorParity R B x) = exteriorParity R C (extAlgHom f x) := by
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact exteriorAlgMap_parity R B x

lemma extAlgHom_deRhamAlgDiff (f : B →ₐ[R] C) (x : ExteriorAlgebra B Ω[B⁄R]) :
    extAlgHom f (deRhamAlgDiff R B x) = deRhamAlgDiff R C (extAlgHom f x) := by
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact exteriorAlgMap_deRhamAlgDiff R B x

lemma extAlgHom_id (x : ExteriorAlgebra B Ω[B⁄R]) :
    extAlgHom (AlgHom.id R B) x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b => simp
  | ι ω =>
    rw [extAlgHom_ι]
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    have hid : kaehlerMapAlgHom (AlgHom.id R B) ω = ω := by
      induction hω using Submodule.span_induction with
      | mem y hy => obtain ⟨a, rfl⟩ := hy; rw [kaehlerMapAlgHom_D]; rfl
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add, hy, hz]
      | smul b y _ hy => rw [kaehlerMapAlgHom_smul, hy]; rfl
    rw [hid]
  | add x y hx hy => rw [map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, hx, hy]

lemma extAlgHom_comp (g : C →ₐ[R] D) (f : B →ₐ[R] C) (x : ExteriorAlgebra B Ω[B⁄R]) :
    extAlgHom (g.comp f) x = extAlgHom g (extAlgHom f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b => simp
  | ι ω => rw [extAlgHom_ι, extAlgHom_ι, extAlgHom_ι, kaehlerMapAlgHom_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

lemma extAlgHom_mem (f : B →ₐ[R] C) {a : ℕ} (x : ⋀[B]^a Ω[B⁄R]) :
    extAlgHom f x.1 ∈ ⋀[C]^a Ω[C⁄R] := by
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact exteriorAlgMap_mem R B x

/-- Induced `R`-linear map on `a`-forms `⋀[B]^a Ω[B⁄R] →ₗ[R] ⋀[C]^a Ω[C⁄R]` along
`f : B →ₐ[R] C`. -/
noncomputable def extFormHom (f : B →ₐ[R] C) (a : ℕ) :
    ⋀[B]^a Ω[B⁄R] →ₗ[R] ⋀[C]^a Ω[C⁄R] where
  toFun x := ⟨extAlgHom f x.1, extAlgHom_mem f x⟩
  map_add' x y := Subtype.ext (map_add (extAlgHom f) x.1 y.1)
  map_smul' r x := Subtype.ext (by
    change extAlgHom f (algebraMap R B r • x.1) = algebraMap R C r • extAlgHom f x.1
    rw [extAlgHom_smul, f.commutes])

@[simp]
lemma coe_extFormHom (f : B →ₐ[R] C) (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    (extFormHom f a x : ExteriorAlgebra C Ω[C⁄R]) = extAlgHom f x.1 := rfl

lemma extFormHom_smul (f : B →ₐ[R] C) (a : ℕ) (b : B) (x : ⋀[B]^a Ω[B⁄R]) :
    extFormHom f a (b • x) = f b • extFormHom f a x :=
  Subtype.ext (extAlgHom_smul f b x.1)

lemma extFormHom_id (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    extFormHom (AlgHom.id R B) a x = x :=
  Subtype.ext (extAlgHom_id x.1)

lemma extFormHom_comp (g : C →ₐ[R] D) (f : B →ₐ[R] C) (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    extFormHom (g.comp f) a x = extFormHom g a (extFormHom f a x) :=
  Subtype.ext (extAlgHom_comp g f x.1)

lemma extFormHom_ιMulti (f : B →ₐ[R] C) (a : ℕ) (v : Fin a → Ω[B⁄R]) :
    extFormHom f a (exteriorPower.ιMulti B a v) =
      exteriorPower.ιMulti C a (fun i ↦ kaehlerMapAlgHom f (v i)) := by
  apply Subtype.ext
  simp only [coe_extFormHom, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    map_list_prod, List.map_ofFn, Function.comp_def, extAlgHom_ι]

lemma extFormHom_deRhamDiff (f : B →ₐ[R] C) (a : ℕ) (x : ⋀[B]^a Ω[B⁄R]) :
    extFormHom f (a + 1) (deRhamDiff R B a x) = deRhamDiff R C a (extFormHom f a x) :=
  Subtype.ext (extAlgHom_deRhamAlgDiff f x.1)

end ExplicitFunctoriality

/-! ### 2. Local Non-Dependent Čech–de Rham DGA -/

section LocalDGA

variable (k B : Type u) [CommRing k] [CommRing B] [Algebra k B]

/-- Iterated exterior parity `P^n` on `ExteriorAlgebra B Ω[B⁄k]`. -/
noncomputable def exteriorParityIter (n : ℕ) (z : ExteriorAlgebra B Ω[B⁄k]) :
    ExteriorAlgebra B Ω[B⁄k] :=
  if Even n then z else exteriorParity k B z

lemma exteriorParityIter_zero (z : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B 0 z = z := by
  simp [exteriorParityIter]

lemma exteriorParityIter_one (z : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B 1 z = exteriorParity k B z := by
  simp [exteriorParityIter]

lemma exteriorParityIter_add (n m : ℕ) (z : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B (n + m) z =
      exteriorParityIter k B n (exteriorParityIter k B m z) := by
  unfold exteriorParityIter
  by_cases hn : Even n <;> by_cases hm : Even m
  · have hnm : Even (n + m) := hn.add hm
    simp [hn, hm, hnm]
  · have hnm : ¬ Even (n + m) := by rw [Nat.even_add]; exact fun h ↦ hm (h.mp hn)
    simp [hn, hm, hnm]
  · have hnm : ¬ Even (n + m) := by rw [Nat.even_add]; exact fun h ↦ hn (h.mpr hm)
    simp [hn, hm, hnm]
  · have hnm : Even (n + m) := by
      rw [Nat.even_add]; exact ⟨fun h ↦ (hn h).elim, fun h ↦ (hm h).elim⟩
    simp [hn, hm, hnm, exteriorParity_invol]

lemma exteriorParityIter_zero_apply (n : ℕ) :
    exteriorParityIter k B n (0 : ExteriorAlgebra B Ω[B⁄k]) = 0 := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_one_apply (n : ℕ) :
    exteriorParityIter k B n (1 : ExteriorAlgebra B Ω[B⁄k]) = 1 := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_add_apply (n : ℕ) (x y : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B n (x + y) =
      exteriorParityIter k B n x + exteriorParityIter k B n y := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_mul (n : ℕ) (x y : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B n (x * y) =
      exteriorParityIter k B n x * exteriorParityIter k B n y := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_smul (n : ℕ) (b : B) (x : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B n (b • x) = b • exteriorParityIter k B n x := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_zsmul (n : ℕ) (c : ℤ) (x : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B n (c • x) = c • exteriorParityIter k B n x := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B n (∑ i ∈ s, f i) = ∑ i ∈ s, exteriorParityIter k B n (f i) := by
  unfold exteriorParityIter; split_ifs <;> simp

lemma exteriorParityIter_deRhamAlgDiff (n : ℕ) (z : ExteriorAlgebra B Ω[B⁄k]) :
    exteriorParityIter k B n (deRhamAlgDiff k B z) =
      (-1 : ℤ) ^ n • deRhamAlgDiff k B (exteriorParityIter k B n z) := by
  unfold exteriorParityIter
  by_cases hn : Even n
  · simp [hn, hn.neg_one_pow]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    simp [hn, hodd.neg_one_pow, exteriorParity_deRhamAlgDiff]

lemma deRhamAlgDiff_exteriorParityIter (n : ℕ) (z : ExteriorAlgebra B Ω[B⁄k]) :
    deRhamAlgDiff k B (exteriorParityIter k B n z) =
      (-1 : ℤ) ^ n • exteriorParityIter k B n (deRhamAlgDiff k B z) := by
  rw [exteriorParityIter_deRhamAlgDiff, ← mul_zsmul, ← pow_add,
    show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_zsmul]

lemma exteriorParityIter_mem_exteriorPower (n a : ℕ) {z : ExteriorAlgebra B Ω[B⁄k]}
    (hz : z ∈ ⋀[B]^a Ω[B⁄k]) :
    exteriorParityIter k B n z ∈ ⋀[B]^a Ω[B⁄k] := by
  unfold exteriorParityIter
  split_ifs
  · exact hz
  · have hp := exteriorParity_mem_exteriorPower k B (⟨z, hz⟩ : ⋀[B]^a Ω[B⁄k])
    rw [hp]
    exact Submodule.smul_mem _ _ hz

lemma extAlgHom_parityIter {C : Type u} [CommRing C] [Algebra k C] (f : B →ₐ[k] C)
    (n : ℕ) (z : ExteriorAlgebra B Ω[B⁄k]) :
    extAlgHom f (exteriorParityIter k B n z) = exteriorParityIter k C n (extAlgHom f z) := by
  unfold exteriorParityIter
  split_ifs
  · rfl
  · exact extAlgHom_parity f z

/-- Local non-dependent Čech–de Rham cochains on an index type `S` with values in `E`. -/
abbrev LocalCochain (S : Type*) (E : Type u) := ∀ r : ℕ, (Fin (r + 1) → S) → E

private lemma cochain_congr {S : Type*} {E : Type u} (y : LocalCochain S E)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (σ₁ : Fin (n₁ + 1) → S) (σ₂ : Fin (n₂ + 1) → S)
    (hσ : ∀ j : Fin (n₁ + 1), σ₁ j = σ₂ ⟨j.1, by omega⟩) :
    y n₁ σ₁ = y n₂ σ₂ := by
  subst hn
  congr 1
  funext j
  exact hσ j

/-- Front slice `σ(0), ..., σ(p)` of a tuple `σ : Fin (r + 1) → S`. -/
def frontTuple {S : Type*} {r : ℕ} (p : Fin (r + 1)) (σ : Fin (r + 1) → S) :
    Fin (p.1 + 1) → S :=
  fun j ↦ σ ⟨j.1, by omega⟩

/-- Back slice `σ(p), ..., σ(r)` of a tuple `σ : Fin (r + 1) → S`. -/
def backTuple {S : Type*} {r : ℕ} (p : Fin (r + 1)) (σ : Fin (r + 1) → S) :
    Fin (r - p.1 + 1) → S :=
  fun j ↦ σ ⟨p.1 + j.1, by omega⟩

/-- Shifted back slice `σ(p + 1), ..., σ(r' + 1)` with length `r' - p + 1`. -/
private def backTupleSucc {S : Type*} {r' : ℕ} (p : Fin (r' + 1)) (σ : Fin (r' + 2) → S) :
    Fin (r' - p.1 + 1) → S :=
  fun j ↦ σ ⟨p.1 + 1 + j.1, by omega⟩

variable {S : Type*}

/-- Unit local cochain: `1` in Čech degree `0`, `0` in degrees `r ≥ 1`. -/
noncomputable def localOne : LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  fun r _ ↦ if r = 0 then 1 else 0

/-- Graded Alexander–Whitney cup product on `LocalCochain S (ExteriorAlgebra B Ω[B⁄k])`. -/
noncomputable def localCup
    (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  fun r σ ↦ ∑ p : Fin (r + 1),
    x p.1 (frontTuple p σ) * exteriorParityIter k B p.1 (y (r - p.1) (backTuple p σ))

/-- Horizontal (de Rham) differential on local Čech–de Rham cochains. -/
noncomputable def localDH
    (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  fun r σ ↦ deRhamAlgDiff k B (x r σ)

/-- Vertical (parity-twisted Čech) differential on local Čech–de Rham cochains. -/
noncomputable def localDV
    (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  fun r σ ↦ match r with
    | 0 => 0
    | r' + 1 => ∑ i : Fin (r' + 2),
        (-1 : ℤ) ^ i.1 • exteriorParity k B (x r' (σ ∘ i.succAbove))

/-- Total differential `dH + dV` on local Čech–de Rham cochains. -/
noncomputable def localDTot
    (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  localDH k B x + localDV k B x

/-- Total parity `(-1)^r • P` on local Čech–de Rham cochains. -/
noncomputable def localTotPar
    (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  fun r σ ↦ (-1 : ℤ) ^ r • exteriorParity k B (x r σ)

lemma localCup_zero_left (y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B 0 y = 0 := by
  funext r σ
  simp [localCup]

lemma localCup_zero_right (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B x 0 = 0 := by
  funext r σ
  simp [localCup, exteriorParityIter_zero_apply]

lemma localCup_add_left (x₁ x₂ y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B (x₁ + x₂) y = localCup k B x₁ y + localCup k B x₂ y := by
  funext r σ
  simp [localCup, add_mul, Finset.sum_add_distrib]

lemma localCup_add_right (x y₁ y₂ : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B x (y₁ + y₂) = localCup k B x y₁ + localCup k B x y₂ := by
  funext r σ
  simp [localCup, exteriorParityIter_add_apply, mul_add, Finset.sum_add_distrib]

lemma localCup_smul_left (b : B) (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B (b • x) y = b • localCup k B x y := by
  funext r σ
  simp [localCup, Finset.smul_sum]

lemma localCup_smul_right (b : B) (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B x (b • y) = b • localCup k B x y := by
  funext r σ
  simp [localCup, Finset.smul_sum, exteriorParityIter_smul]

lemma localCup_one_left (y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B (localOne k B) y = y := by
  funext r σ
  simp only [localCup, localOne]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp only [Fin.val_zero, ↓reduceIte, one_mul, exteriorParityIter_zero]
    exact cochain_congr y (Nat.sub_zero r) (backTuple 0 σ) σ fun j ↦
      congrArg σ (Fin.ext (Nat.zero_add j.1))
  · intro p _ hp
    have hp0 : p.1 ≠ 0 := fun h ↦ hp (Fin.ext h)
    simp [hp0]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma localCup_one_right (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B x (localOne k B) = x := by
  funext r σ
  simp only [localCup, localOne]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp only [Fin.val_last, Nat.sub_self, ↓reduceIte, exteriorParityIter_one_apply, mul_one]
    exact cochain_congr x rfl (frontTuple (Fin.last r) σ) σ fun _ ↦ rfl
  · intro p _ hp
    have hsub : r - p.1 ≠ 0 := by
      have : p.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2) (fun h ↦ hp (Fin.ext h))
      omega
    simp [hsub, exteriorParityIter_zero_apply]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma localDTot_add (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localDTot k B (x + y) = localDTot k B x + localDTot k B y := by
  funext r σ
  simp only [localDTot, Pi.add_apply, localDH, map_add, localDV]
  cases r with
  | zero => simp
  | succ r' =>
    simp only [smul_add, Finset.sum_add_distrib]
    abel

lemma localDTot_zsmul (c : ℤ) (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localDTot k B (c • x) = c • localDTot k B x := by
  funext r σ
  simp only [localDTot, Pi.add_apply, Pi.smul_apply, localDH, map_zsmul, localDV]
  cases r with
  | zero => simp
  | succ r' =>
    simp only [smul_add, Finset.smul_sum, smul_comm _ c]

lemma localDTot_smul_of_D_eq_zero {b : B} (hb : KaehlerDifferential.D k B b = 0)
    (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localDTot k B (b • x) = b • localDTot k B x := by
  funext r σ
  simp only [localDTot, Pi.add_apply, Pi.smul_apply, localDH, deRhamAlgDiff_smul, hb, map_zero,
    zero_mul, zero_add, localDV]
  cases r with
  | zero => simp
  | succ r' =>
    simp only [map_smul, smul_add, Finset.smul_sum, smul_comm _ b]

lemma localDTot_one : localDTot k B (localOne k B (S := S)) = 0 := by
  funext r σ
  simp only [localDTot, Pi.add_apply, Pi.zero_apply, localDH, localDV, localOne]
  cases r with
  | zero =>
    rw [ite_eq_left rfl, ← map_one (algebraMap B (ExteriorAlgebra B Ω[B⁄k])),
      deRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero, add_zero]
  | succ r' =>
    rw [ite_eq_right (Nat.succ_ne_zero r'), map_zero, zero_add]
    cases r' with
    | zero =>
      simp [Fin.sum_univ_two]
    | succ r'' =>
      simp

/-- Horizontal graded Leibniz rule: `dH (x ⋆ y) = dH x ⋆ y + totPar x ⋆ dH y`. -/
lemma localDH_cup (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localDH k B (localCup k B x y) =
      localCup k B (localDH k B x) y + localCup k B (localTotPar k B x) (localDH k B y) := by
  funext r σ
  simp only [localDH, localCup, Pi.add_apply, map_sum, deRhamAlgDiff_mul, localTotPar,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [deRhamAlgDiff_exteriorParityIter, mul_smul_comm, smul_mul_assoc]

/-- Vertical graded Leibniz rule: `dV (x ⋆ y) = dV x ⋆ y + totPar x ⋆ dV y`. -/
lemma localDV_cup (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localDV k B (localCup k B x y) =
      localCup k B (localDV k B x) y + localCup k B (localTotPar k B x) (localDV k B y) := by
  funext r σ
  cases r with
  | zero =>
    simp [localDV, localCup, exteriorParityIter_zero_apply]
  | succ r' =>
    -- Expand `dV (x ⋆ y)` as a double sum over `p : Fin (r' + 1)` and `i : Fin (r' + 2)`.
    have hL : localDV k B (localCup k B x y) (r' + 1) σ =
        ∑ p : Fin (r' + 1), ∑ i : Fin (r' + 2), (-1 : ℤ) ^ i.1 •
          (exteriorParity k B (x p.1 (frontTuple p (σ ∘ i.succAbove))) *
            exteriorParityIter k B (p.1 + 1)
              (y (r' - p.1) (backTuple p (σ ∘ i.succAbove)))) := by
      simp only [localDV, localCup, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, show p.1 + 1 = 1 + p.1 by omega, exteriorParityIter_add, exteriorParityIter_one]
    -- Expand `(dV x ⋆ y) (r' + 1) σ`: drop `q = 0` (`dV x 0 = 0`) and reindex `q = p + 1`.
    have hR1 : localCup k B (localDV k B x) y (r' + 1) σ =
        ∑ p : Fin (r' + 1),
          ((∑ i : Fin (p.1 + 1), (-1 : ℤ) ^ i.1 •
            (exteriorParity k B
              (x p.1 (frontTuple p (σ ∘ (Fin.castLE (by omega) i).succAbove))) *
              exteriorParityIter k B (p.1 + 1)
                (y (r' - p.1) (backTuple p (σ ∘ (Fin.castLE (by omega) i).succAbove))))) +
           (-1 : ℤ) ^ (p.1 + 1) •
            (exteriorParity k B (x p.1 (frontTuple p.castSucc σ)) *
              exteriorParityIter k B (p.1 + 1)
                (y (r' - p.1) (backTupleSucc p σ)))) := by
      simp only [localCup]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, localDV, zero_mul, zero_add, Fin.val_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc]
        congr 2
        · congr 1
          refine cochain_congr x rfl _ _ fun j ↦ ?_
          simp only [frontTuple, Function.comp_apply, Fin.succAbove]
          by_cases hj : j.1 < i.1
          · have h1 : j.castSucc < i.castSucc := Fin.mk_lt_mk.mpr hj
            have h2 : (⟨j.1, by omega⟩ : Fin (r' + 2)) < Fin.castLE (by omega) i :=
              Fin.mk_lt_mk.mpr hj
            simp [h1, h2]
          · have h1 : ¬ j.castSucc < i.castSucc := fun h ↦ hj (Fin.mk_lt_mk.mp h)
            have h2 : ¬ (⟨j.1, by omega⟩ : Fin (r' + 2)) < Fin.castLE (by omega) i :=
              fun h ↦ hj (Fin.mk_lt_mk.mp h)
            simp [h1, h2]
        · congr 1
          refine cochain_congr y (Nat.succ_sub_succ_eq_sub r' p.1) _ _ fun j ↦ ?_
          simp only [backTuple, Function.comp_apply, Fin.succAbove]
          have h2 : ¬ (⟨p.1 + j.1, by omega⟩ : Fin (r' + 1)).castSucc <
              Fin.castLE (by omega) i := by
            intro h
            have : p.1 + j.1 < i.1 := Fin.mk_lt_mk.mp h
            omega
          simp only [h2, ↓reduceIte, Fin.val_succ]
          exact congrArg σ (Fin.ext (by dsimp; omega))
      · simp only [Fin.val_last, smul_mul_assoc]
        congr 2
        · congr 1
          refine cochain_congr x rfl _ _ fun j ↦ ?_
          simp [frontTuple, Fin.succAbove_last]
        · congr 1
          refine cochain_congr y (Nat.succ_sub_succ_eq_sub r' p.1) _ _ fun j ↦ ?_
          simp only [backTuple, backTupleSucc, Fin.val_succ]
    -- Expand `(totPar x ⋆ dV y) (r' + 1) σ`: drop `q = last` (`dV y 0 = 0`).
    have hR2 : localCup k B (localTotPar k B x) (localDV k B y) (r' + 1) σ =
        ∑ p : Fin (r' + 1),
          ((-1 : ℤ) ^ p.1 •
            (exteriorParity k B (x p.1 (frontTuple p.castSucc σ)) *
              exteriorParityIter k B (p.1 + 1)
                (y (r' - p.1) (backTupleSucc p σ))) +
           ∑ j : Fin (r' - p.1 + 1), (-1 : ℤ) ^ (p.1 + (j.1 + 1)) •
            (exteriorParity k B
              (x p.1 (frontTuple p
                (σ ∘ (⟨p.1 + (j.1 + 1), by omega⟩ : Fin (r' + 2)).succAbove))) *
              exteriorParityIter k B (p.1 + 1)
                (y (r' - p.1) (backTuple p
                  (σ ∘ (⟨p.1 + (j.1 + 1), by omega⟩ : Fin (r' + 2)).succAbove))))) := by
      simp only [localCup]
      rw [Fin.sum_univ_castSucc]
      have hlast0 : localDV k B y (r' + 1 - (Fin.last (r' + 1)).1)
          (backTuple (Fin.last (r' + 1)) σ) = 0 := by
        have hzero : ∀ (m : ℕ), m = 0 → ∀ τ, localDV k B y m τ = 0 := by
          rintro _ rfl _; rfl
        exact hzero _ (Nat.sub_self _) _
      rw [hlast0, exteriorParityIter_zero_apply, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Fin.val_castSucc]
      have hsub : r' + 1 - p.1 = (r' - p.1) + 1 := by omega
      have htrans : ∀ (n m : ℕ) (hm : n = m + 1) (τ : Fin (n + 1) → S),
          localDV k B y n τ =
            ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.1 •
              exteriorParity k B (y m (fun t ↦ τ ⟨(j.succAbove t).1, by omega⟩)) := by
        intro n m hm τ
        subst hm
        rfl
      rw [htrans (r' + 1 - p.1) (r' - p.1) hsub, exteriorParityIter_sum, Finset.mul_sum,
        Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, pow_zero, one_zsmul, localTotPar, smul_mul_assoc]
        rw [exteriorParityIter_add, exteriorParityIter_one]
        congr 4
        refine cochain_congr y rfl _ _ fun t ↦ ?_
        simp only [backTuple, backTupleSucc, Fin.succAbove_zero, Fin.val_succ]
        exact congrArg σ (Fin.ext (by dsimp; omega))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [localTotPar, Fin.val_succ, exteriorParityIter_zsmul, mul_smul_comm,
          smul_mul_assoc, ← mul_zsmul, ← pow_add]
        rw [Nat.add_comm (j.1 + 1) p.1, exteriorParityIter_add, exteriorParityIter_one]
        congr 1
        congr 1
        · congr 1
          refine cochain_congr x rfl _ _ fun t ↦ ?_
          simp only [frontTuple, Function.comp_apply, Fin.succAbove]
          have hlt : t.1 < p.1 + (j.1 + 1) := by omega
          simp [hlt]
        · congr 2
          refine cochain_congr y rfl _ _ fun t ↦ ?_
          simp only [backTuple, Function.comp_apply, Fin.succAbove]
          by_cases ht : t.1 < j.1 + 1
          · have h1 : t.castSucc < j.succ := Fin.mk_lt_mk.mpr ht
            have hle : t ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
            simp [h1, hle]
          · have h1 : ¬ t.castSucc < j.succ := fun h ↦ ht (Fin.mk_lt_mk.mp h)
            have h2 : ¬ (⟨p.1 + t.1, by omega⟩ : Fin (r' + 1)).castSucc <
                (⟨p.1 + (j.1 + 1), by omega⟩ : Fin (r' + 2)) := by
              intro h
              have : p.1 + t.1 < p.1 + (j.1 + 1) := Fin.mk_lt_mk.mp h
              omega
            simp only [h1, h2, ↓reduceIte, Fin.val_succ]
            exact congrArg σ (Fin.ext (by dsimp; omega))
    -- Combine `hL`, `hR1`, `hR2`: boundary terms cancel and sums partition `Fin (r' + 2)`.
    simp only [Pi.add_apply]
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcancel : ∀ (X Y Z : ExteriorAlgebra B Ω[B⁄k]),
        (X + (-1 : ℤ) ^ (p.1 + 1) • Z) + ((-1 : ℤ) ^ p.1 • Z + Y) = X + Y := by
      intro X Y Z
      have hsign : (-1 : ℤ) ^ (p.1 + 1) • Z + (-1 : ℤ) ^ p.1 • Z = 0 := by
        rw [← add_zsmul, pow_succ]; ring_nf; exact zero_zsmul Z
      calc (X + (-1 : ℤ) ^ (p.1 + 1) • Z) + ((-1 : ℤ) ^ p.1 • Z + Y)
          = X + ((-1 : ℤ) ^ (p.1 + 1) • Z + (-1 : ℤ) ^ p.1 • Z) + Y := by abel
        _ = X + Y := by rw [hsign, add_zero]
    rw [hcancel]
    let F : Fin (r' + 2) → ExteriorAlgebra B Ω[B⁄k] := fun i ↦
      (-1 : ℤ) ^ i.1 • (exteriorParity k B (x p.1 (frontTuple p (σ ∘ i.succAbove))) *
        exteriorParityIter k B (p.1 + 1) (y (r' - p.1) (backTuple p (σ ∘ i.succAbove))))
    change ∑ i : Fin (r' + 2), F i =
      (∑ i : Fin (p.1 + 1), F (Fin.castLE (by omega) i)) +
      (∑ j : Fin (r' - p.1 + 1), F ⟨p.1 + (j.1 + 1), by omega⟩)
    let e : Fin ((p.1 + 1) + (r' - p.1 + 1)) ≃ Fin (r' + 2) := finCongr (by omega)
    rw [← Equiv.sum_comp e F, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ congrArg F (Fin.ext (by dsimp [e]; omega))

/-- Total graded Leibniz rule: `dTot (x ⋆ y) = dTot x ⋆ y + totPar x ⋆ dTot y`. -/
lemma localDTot_cup (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localDTot k B (localCup k B x y) =
      localCup k B (localDTot k B x) y + localCup k B (localTotPar k B x) (localDTot k B y) := by
  simp only [localDTot, localDH_cup, localDV_cup, localCup_add_left, localCup_add_right]
  abel

theorem localDH_apply (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) (r : ℕ)
    (σ : Fin (r + 1) → S) :
    localDH k B x r σ = deRhamAlgDiff k B (x r σ) := by
  unfold localDH; rfl

theorem localDV_zero (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) (σ : Fin 1 → S) :
    localDV k B x 0 σ = 0 := by
  unfold localDV; rfl

theorem localDV_succ (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) (r' : ℕ)
    (σ : Fin (r' + 2) → S) :
    localDV k B x (r' + 1) σ =
      ∑ i : Fin (r' + 2), (-1 : ℤ) ^ i.1 • exteriorParity k B (x r' (σ ∘ i.succAbove)) := by
  unfold localDV; rfl

theorem localDTot_apply (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) (r : ℕ)
    (σ : Fin (r + 1) → S) :
    localDTot k B x r σ = localDH k B x r σ + localDV k B x r σ := by
  unfold localDTot; rfl

end LocalDGA

/-! ### 3. Local Degree-1 Cocycle `ψ`, Antisymmetrized `Ψ_a`, and Unified Cocycle Identity -/

section LocalPsi

variable {k : Type u} [Field k]
variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B' B] [IsScalarTower k B' B]

/-- For prime `p` with `(p : k) = 0` and `a < p`, `(a! : k) ≠ 0`. -/
lemma nat_factorial_cast_ne_zero {p : ℕ} [hp : Fact p.Prime] (hk : (p : k) = 0)
    {a : ℕ} (ha : a < p) : (a.factorial : k) ≠ 0 := by
  have hchar : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hk
  intro h0
  have hdvd : p ∣ a.factorial := (CharP.cast_eq_zero_iff k p a.factorial).mp h0
  have hle : p ≤ a := (Nat.Prime.dvd_factorial hp.out).mp hdvd
  omega

/-- Local Čech–de Rham `1`-cochain `ψ(ω)` with degree-0 value `ι (φ_u ω)` and degree-1 value
`algebraMap (h_{u,v} ω)`. -/
noncomputable def psiOne {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B)) :
    Ω[B'⁄k] →ₗ[B'] LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) where
  toFun ω r σ := match r with
    | 0 => ExteriorAlgebra.ι B (φ (σ 0) ω)
    | 1 => algebraMap B (ExteriorAlgebra B Ω[B⁄k]) (h (σ 0) (σ 1) ω)
    | _ + 2 => 0
  map_add' ω₁ ω₂ := by
    funext r σ
    cases r with
    | zero => simp
    | succ r' => cases r' <;> simp
  map_smul' b' ω := by
    funext r σ
    cases r with
    | zero =>
      simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
      rw [← algebraMap_smul B b', map_smul, algebraMap_smul]
    | succ r' =>
      cases r' with
      | zero =>
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
        rw [← algebraMap_smul B b', smul_eq_mul, map_mul, ← Algebra.smul_def, algebraMap_smul]
      | succ _ => simp

lemma localDTot_psiOne {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (hφ_d : ∀ u ω, deRhamAlgDiff k B (ExteriorAlgebra.ι B (φ u ω)) = 0)
    (hD_h : ∀ u v ω, KaehlerDifferential.D k B (h u v ω) = φ v ω - φ u ω)
    (hh_cocycle : ∀ u v w ω, h u v ω + h v w ω = h u w ω)
    (ω : Ω[B'⁄k]) :
    localDTot k B (psiOne φ h ω) = 0 := by
  funext r σ
  simp only [localDTot, Pi.add_apply, Pi.zero_apply, localDH, localDV]
  cases r with
  | zero =>
    change deRhamAlgDiff k B (ExteriorAlgebra.ι B (φ (σ 0) ω)) + 0 = 0
    rw [hφ_d, add_zero]
  | succ r' =>
    cases r' with
    | zero =>
      change deRhamAlgDiff k B (algebraMap B _ (h (σ 0) (σ 1) ω)) +
          ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
            exteriorParity k B (ExteriorAlgebra.ι B (φ (σ (i.succAbove 0)) ω)) = 0
      rw [deRhamAlgDiff_algebraMap, hD_h, map_sub, Fin.sum_univ_two]
      have h00 : (0 : Fin 2).succAbove 0 = 1 := rfl
      have h10 : (1 : Fin 2).succAbove 0 = 0 := rfl
      simp only [Fin.val_zero, pow_zero, one_zsmul, h00, exteriorParity_ι,
        Fin.val_one, pow_one, neg_one_zsmul, h10, neg_neg]
      abel
    | succ r'' =>
      cases r'' with
      | zero =>
        change deRhamAlgDiff k B 0 +
            ∑ i : Fin 3, (-1 : ℤ) ^ i.1 •
              exteriorParity k B
                (algebraMap B _ (h (σ (i.succAbove 0)) (σ (i.succAbove 1)) ω)) = 0
        rw [map_zero, zero_add, Fin.sum_univ_three]
        have h00 : (0 : Fin 3).succAbove 0 = 1 := rfl
        have h01 : (0 : Fin 3).succAbove 1 = 2 := rfl
        have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
        have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
        have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
        have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
          Fin.val_two, even_two, Even.neg_one_pow, exteriorParity_algebraMap,
          h00, h01, h10, h11, h20, h21]
        rw [← hh_cocycle (σ 0) (σ 1) (σ 2) ω, map_add]
        abel
      | succ _ =>
        change deRhamAlgDiff k B 0 + ∑ i : Fin _, (-1 : ℤ) ^ i.1 • exteriorParity k B 0 = 0
        simp

private lemma localCup_smul_left' {S : Type*} (b' : B')
    (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B (b' • x) y = b' • localCup k B x y := by
  have h1 : b' • x = algebraMap B' B b' • x := by
    funext r σ; exact (algebraMap_smul B b' (x r σ)).symm
  have h2 : b' • localCup k B x y = algebraMap B' B b' • localCup k B x y := by
    funext r σ; exact (algebraMap_smul B b' (localCup k B x y r σ)).symm
  rw [h1, h2, localCup_smul_left]

private lemma localCup_smul_right' {S : Type*} (b' : B')
    (x y : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])) :
    localCup k B x (b' • y) = b' • localCup k B x y := by
  have h1 : b' • y = algebraMap B' B b' • y := by
    funext r σ; exact (algebraMap_smul B b' (y r σ)).symm
  have h2 : b' • localCup k B x y = algebraMap B' B b' • localCup k B x y := by
    funext r σ; exact (algebraMap_smul B b' (localCup k B x y r σ)).symm
  rw [h1, h2, localCup_smul_right]

/-- `a`-fold cup product of `psiOne` as a `B'`-multilinear map on `Fin a → Ω[B'⁄k]`. -/
noncomputable def psiProd {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B)) :
    ∀ a : ℕ, MultilinearMap (RingHom.id B') (fun _ : Fin a ↦ Ω[B'⁄k])
      (LocalCochain S (ExteriorAlgebra B Ω[B⁄k]))
  | 0 =>
    { toFun := fun _ ↦ localOne k B
      map_update_add' := fun _ i _ _ ↦ i.elim0
      map_update_smul' := fun _ i _ _ ↦ i.elim0 }
  | a + 1 =>
    { toFun := fun v ↦ localCup k B (psiOne φ h (v 0)) (psiProd φ h a (Fin.tail v))
      map_update_add' := fun v i x y ↦ by
        cases i using Fin.cases with
        | zero =>
          have htail : ∀ z : Ω[B'⁄k], Fin.tail (Function.update v 0 z) = Fin.tail v := fun z ↦ by
            funext t; simp [Fin.tail]
          simp only [Function.update_self, htail, map_add, localCup_add_left]
        | succ j =>
          have htail : ∀ z : Ω[B'⁄k],
              Fin.tail (Function.update v j.succ z) = Function.update (Fin.tail v) j z :=
            fun z ↦ by funext t; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
          simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail,
            MultilinearMap.map_update_add, localCup_add_right]
      map_update_smul' := fun v i b' x ↦ by
        cases i using Fin.cases with
        | zero =>
          have htail : ∀ z : Ω[B'⁄k], Fin.tail (Function.update v 0 z) = Fin.tail v := fun z ↦ by
            funext t; simp [Fin.tail]
          simp only [Function.update_self, htail, map_smul]
          exact localCup_smul_left' b' _ _
        | succ j =>
          have htail : ∀ z : Ω[B'⁄k],
              Fin.tail (Function.update v j.succ z) = Function.update (Fin.tail v) j z :=
            fun z ↦ by funext t; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
          simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail,
            MultilinearMap.map_update_smul]
          exact localCup_smul_right' b' _ _ }

lemma localDTot_psiProd {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (hφ_d : ∀ u ω, deRhamAlgDiff k B (ExteriorAlgebra.ι B (φ u ω)) = 0)
    (hD_h : ∀ u v ω, KaehlerDifferential.D k B (h u v ω) = φ v ω - φ u ω)
    (hh_cocycle : ∀ u v w ω, h u v ω + h v w ω = h u w ω)
    (a : ℕ) (v : Fin a → Ω[B'⁄k]) :
    localDTot k B (psiProd φ h a v) = 0 := by
  induction a with
  | zero => exact localDTot_one k B
  | succ a ih =>
    change localDTot k B (localCup k B (psiOne φ h (v 0)) (psiProd φ h a (Fin.tail v))) = 0
    rw [localDTot_cup, localDTot_psiOne φ h hφ_d hD_h hh_cocycle (v 0),
      ih (Fin.tail v), localCup_zero_left, localCup_zero_right, add_zero]

lemma psiProd_eq_zero_of_lt {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (v : Fin a → Ω[B'⁄k]) (r : ℕ) (σ : Fin (r + 1) → S) (har : a < r) :
    psiProd φ h a v r σ = 0 := by
  induction a generalizing r with
  | zero =>
    change localOne k B r σ = 0
    simp [localOne, Nat.ne_of_gt har]
  | succ a ih =>
    change localCup k B (psiOne φ h (v 0)) (psiProd φ h a (Fin.tail v)) r σ = 0
    simp only [localCup]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rcases q with ⟨q, hq⟩
    match q with
    | 0 =>
      simp only [Fin.val_mk, Nat.sub_zero]
      rw [ih (Fin.tail v) r (backTuple ⟨0, hq⟩ σ) (by omega), exteriorParityIter_zero_apply,
        mul_zero]
    | 1 =>
      simp only [Fin.val_mk]
      rw [ih (Fin.tail v) (r - 1) (backTuple ⟨1, hq⟩ σ) (by omega),
        exteriorParityIter_zero_apply, mul_zero]
    | q' + 2 =>
      change 0 * _ = 0
      rw [zero_mul]

lemma psiProd_mem_exteriorPower {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (v : Fin a → Ω[B'⁄k]) (r : ℕ) (σ : Fin (r + 1) → S) (hra : r ≤ a) :
    psiProd φ h a v r σ ∈ ⋀[B]^(a - r) Ω[B⁄k] := by
  induction a generalizing r with
  | zero =>
    have hr : r = 0 := by omega
    subst hr
    change (1 : ExteriorAlgebra B Ω[B⁄k]) ∈ ⋀[B]^0 Ω[B⁄k]
    simp [ExteriorAlgebra.exteriorPower]
  | succ a ih =>
    change localCup k B (psiOne φ h (v 0)) (psiProd φ h a (Fin.tail v)) r σ ∈
      ⋀[B]^(a + 1 - r) Ω[B⁄k]
    simp only [localCup]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    rcases q with ⟨q, hq⟩
    match q with
    | 0 =>
      simp only [Fin.val_mk, Nat.sub_zero]
      by_cases hra' : r ≤ a
      · have h1 : ExteriorAlgebra.ι B (φ (frontTuple ⟨0, hq⟩ σ 0) (v 0)) ∈
            ⋀[B]^1 Ω[B⁄k] := by
          simp [ExteriorAlgebra.exteriorPower]
        have h2 := exteriorParityIter_mem_exteriorPower k B 0 (a - r)
          (ih (Fin.tail v) r (backTuple ⟨0, hq⟩ σ) hra')
        have hmul := mul_mem_exteriorPower k B h1 h2
        have hdeg : 1 + (a - r) = a + 1 - r := by omega
        rw [hdeg] at hmul
        exact hmul
      · rw [psiProd_eq_zero_of_lt φ h a (Fin.tail v) r _ (by omega),
          exteriorParityIter_zero_apply, mul_zero]
        exact Submodule.zero_mem _
    | 1 =>
      simp only [Fin.val_mk]
      have h1 : algebraMap B (ExteriorAlgebra B Ω[B⁄k])
          (h (frontTuple ⟨1, hq⟩ σ 0) (frontTuple ⟨1, hq⟩ σ 1) (v 0)) ∈ ⋀[B]^0 Ω[B⁄k] := by
        have : algebraMap B (ExteriorAlgebra B Ω[B⁄k])
            (h (frontTuple ⟨1, hq⟩ σ 0) (frontTuple ⟨1, hq⟩ σ 1) (v 0)) =
            (h (frontTuple ⟨1, hq⟩ σ 0) (frontTuple ⟨1, hq⟩ σ 1) (v 0)) •
              (1 : ExteriorAlgebra B Ω[B⁄k]) := by
          rw [Algebra.smul_def, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (by simp [ExteriorAlgebra.exteriorPower])
      have h2 := exteriorParityIter_mem_exteriorPower k B 1 (a - (r - 1))
        (ih (Fin.tail v) (r - 1) (backTuple ⟨1, hq⟩ σ) (by omega))
      have hmul := mul_mem_exteriorPower k B h1 h2
      have hdeg : 0 + (a - (r - 1)) = a + 1 - r := by omega
      rw [hdeg] at hmul
      exact hmul
    | q' + 2 =>
      change 0 * _ ∈ _
      rw [zero_mul]
      exact Submodule.zero_mem _

lemma psiProd_zero_apply {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (v : Fin a → Ω[B'⁄k]) (u : S) :
    psiProd φ h a v 0 (fun _ ↦ u) = ExteriorAlgebra.ιMulti B a (φ u ∘ v) := by
  induction a with
  | zero =>
    simp [psiProd, localOne, ExteriorAlgebra.ιMulti_zero_apply]
  | succ a ih =>
    change ∑ p : Fin 1, psiOne φ h (v 0) p.1 (frontTuple p (fun _ ↦ u)) *
        exteriorParityIter k B p.1 (psiProd φ h a (Fin.tail v) (0 - p.1)
          (backTuple p (fun _ ↦ u))) = _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, exteriorParityIter_zero]
    change ExteriorAlgebra.ι B (φ u (v 0)) * psiProd φ h a (Fin.tail v) 0 (fun _ ↦ u) = _
    rw [ih (Fin.tail v), ExteriorAlgebra.ιMulti_succ_apply]
    rfl

lemma extAlgHom_psiProd {C C' : Type u} [CommRing C] [CommRing C']
    [Algebra k C] [Algebra k C'] [Algebra C' C] [IsScalarTower k C' C]
    {S₁ S₂ : Type*}
    (g : B →ₐ[k] C) (g' : B' →ₐ[k] C')
    (s : S₁ → S₂)
    (φ₁ : S₁ → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k])) (h₁ : S₁ → S₁ → (Ω[B'⁄k] →ₗ[B'] B))
    (φ₂ : S₂ → (Ω[C'⁄k] →ₗ[C'] Ω[C⁄k])) (h₂ : S₂ → S₂ → (Ω[C'⁄k] →ₗ[C'] C))
    (hφ : ∀ u ω, kaehlerMapAlgHom g (φ₁ u ω) = φ₂ (s u) (kaehlerMapAlgHom g' ω))
    (hh : ∀ u v ω, g (h₁ u v ω) = h₂ (s u) (s v) (kaehlerMapAlgHom g' ω))
    (a : ℕ) (v : Fin a → Ω[B'⁄k]) (r : ℕ) (σ : Fin (r + 1) → S₁) :
    extAlgHom g (psiProd φ₁ h₁ a v r σ) =
      psiProd φ₂ h₂ a (fun i ↦ kaehlerMapAlgHom g' (v i)) r (s ∘ σ) := by
  induction a generalizing r with
  | zero =>
    change extAlgHom g (localOne k B r σ) = localOne k C r (s ∘ σ)
    unfold localOne; split_ifs <;> simp
  | succ a ih =>
    change extAlgHom g
        (localCup k B (psiOne φ₁ h₁ (v 0)) (psiProd φ₁ h₁ a (Fin.tail v)) r σ) =
      localCup k C (psiOne φ₂ h₂ (kaehlerMapAlgHom g' (v 0)))
        (psiProd φ₂ h₂ a (Fin.tail (fun i ↦ kaehlerMapAlgHom g' (v i)))) r (s ∘ σ)
    simp only [localCup, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, extAlgHom_parityIter, ih (Fin.tail v) (r - q.1) (backTuple q σ)]
    congr 1
    rcases q with ⟨q, hq⟩
    match q with
    | 0 => simp [psiOne, frontTuple, hφ]
    | 1 => simp [psiOne, frontTuple, hh]
    | q' + 2 => simp [psiOne]

/-- Antisymmetrized `a`-form Čech–de Rham cochain map `(1/a!) Alt(ψ^⋆a)` for `a < p`. -/
noncomputable def psiAlt {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) :
    ⋀[B']^a Ω[B'⁄k] →ₗ[B'] LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
  exteriorPower.alternatingMapLinearEquiv
    (algebraMap k B' ((a.factorial : k)⁻¹) • MultilinearMap.alternatization (psiProd φ h a))

lemma psiAlt_ιMulti {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (v : Fin a → Ω[B'⁄k]) :
    psiAlt φ h a (exteriorPower.ιMulti B' a v) =
      algebraMap k B' ((a.factorial : k)⁻¹) •
        ∑ π : Equiv.Perm (Fin a), Equiv.Perm.sign π • psiProd φ h a (v ∘ π) := by
  rw [psiAlt, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    smul_apply, MultilinearMap.alternatization_apply]
  rfl

lemma localDTot_psiAlt {S : Type*}
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (hφ_d : ∀ u ω, deRhamAlgDiff k B (ExteriorAlgebra.ι B (φ u ω)) = 0)
    (hD_h : ∀ u v ω, KaehlerDifferential.D k B (h u v ω) = φ v ω - φ u ω)
    (hh_cocycle : ∀ u v w ω, h u v ω + h v w ω = h u w ω)
    (a : ℕ) (ω : ⋀[B']^a Ω[B'⁄k]) :
    localDTot k B (psiAlt φ h a ω) = 0 := by
  have hsmulB : ∀ (b' : B') (x : LocalCochain S (ExteriorAlgebra B Ω[B⁄k])),
      b' • x = algebraMap B' B b' • x := fun b' x ↦ by
    funext r σ; exact (algebraMap_smul B b' (x r σ)).symm
  have hmem : ω ∈ Submodule.span B' (Set.range (exteriorPower.ιMulti B' a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [psiAlt_ιMulti, hsmulB, localDTot_smul_of_D_eq_zero k B (hD_Frel _)]
    have hsum : localDTot k B
        (∑ π : Equiv.Perm (Fin a), Equiv.Perm.sign π • psiProd φ h a (v ∘ π)) = 0 := by
      let dLin : LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) →+
          LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) :=
        { toFun := localDTot k B
          map_zero' := by
            funext r σ
            simp only [localDTot, Pi.add_apply, Pi.zero_apply, localDH, map_zero, localDV]
            cases r <;> simp
          map_add' := localDTot_add k B }
      change dLin _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      change localDTot k B ((Equiv.Perm.sign π : ℤ) • psiProd φ h a (v ∘ π)) = 0
      rw [localDTot_zsmul, localDTot_psiProd φ h hφ_d hD_h hh_cocycle a (v ∘ π), smul_zero]
    rw [hsum, smul_zero]
  | zero =>
    rw [map_zero]
    funext r σ
    simp only [localDTot, Pi.add_apply, Pi.zero_apply, localDH, map_zero, localDV]
    cases r <;> simp
  | add y z _ _ hy hz => rw [map_add, localDTot_add, hy, hz, add_zero]
  | smul b' y _ hy =>
    rw [map_smul, hsmulB, localDTot_smul_of_D_eq_zero k B (hD_Frel b'), hy, smul_zero]

lemma psiAlt_eq_zero_of_lt {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (ω : ⋀[B']^a Ω[B'⁄k]) (r : ℕ) (σ : Fin (r + 1) → S) (har : a < r) :
    psiAlt φ h a ω r σ = 0 := by
  have hmem : ω ∈ Submodule.span B' (Set.range (exteriorPower.ιMulti B' a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [psiAlt_ιMulti]
    simp only [Pi.smul_apply, Finset.sum_apply]
    have h0 : ∀ π : Equiv.Perm (Fin a), psiProd φ h a (v ∘ π) r σ = 0 :=
      fun π ↦ psiProd_eq_zero_of_lt φ h a (v ∘ π) r σ har
    simp [h0]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul b' y _ hy => simp [hy]

lemma psiAlt_mem_exteriorPower {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (ω : ⋀[B']^a Ω[B'⁄k]) (r : ℕ) (σ : Fin (r + 1) → S) (hra : r ≤ a) :
    psiAlt φ h a ω r σ ∈ ⋀[B]^(a - r) Ω[B⁄k] := by
  have hmem : ω ∈ Submodule.span B' (Set.range (exteriorPower.ιMulti B' a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [psiAlt_ιMulti]
    simp only [Pi.smul_apply, Finset.sum_apply]
    rw [← algebraMap_smul B (algebraMap k B' ((a.factorial : k)⁻¹))]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ ↦ ?_)
    exact Submodule.smul_mem _ _ (psiProd_mem_exteriorPower φ h a (v ∘ π) r σ hra)
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, Pi.add_apply]; exact Submodule.add_mem _ hy hz
  | smul b' y _ hy =>
    simp only [map_smul, Pi.smul_apply]
    rw [← algebraMap_smul B b']
    exact Submodule.smul_mem _ _ hy

/-- At Čech degree `r = 0` on `(u)`, `psiAlt` recovers `exteriorWedgeMap (φ u) a` whenever
`a < p`. -/
lemma psiAlt_zero_eq_exteriorWedgeMap {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0) {S : Type*}
    (φ : S → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h : S → S → (Ω[B'⁄k] →ₗ[B'] B))
    (a : ℕ) (ha : a < p) (u : S) (ω : ⋀[B']^a Ω[B'⁄k]) :
    psiAlt φ h a ω 0 (fun _ ↦ u) =
      (exteriorWedgeMap (φ u) a ω : ExteriorAlgebra B Ω[B⁄k]) := by
  let ev0 : LocalCochain S (ExteriorAlgebra B Ω[B⁄k]) →ₗ[B'] ExteriorAlgebra B Ω[B⁄k] :=
    { toFun := fun c ↦ c 0 (fun _ ↦ u)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let wedgeAlt : Ω[B'⁄k] [⋀^Fin a]→ₗ[B'] ExteriorAlgebra B Ω[B⁄k] :=
    { toFun := fun v ↦ ExteriorAlgebra.ιMulti B a (φ u ∘ v)
      map_update_add' := fun v i x y ↦ by
        have hcomp : ∀ z,
            φ u ∘ Function.update v i z = Function.update (φ u ∘ v) i (φ u z) := fun z ↦ by
          funext j; simp only [Function.comp_apply, Function.update_apply]; split_ifs <;> rfl
        rw [hcomp, hcomp, hcomp, map_add, AlternatingMap.map_update_add]
      map_update_smul' := fun v i b' x ↦ by
        have hcomp : ∀ z,
            φ u ∘ Function.update v i z = Function.update (φ u ∘ v) i (φ u z) := fun z ↦ by
          funext j; simp only [Function.comp_apply, Function.update_apply]; split_ifs <;> rfl
        rw [hcomp, hcomp, map_smul, ← algebraMap_smul B b', AlternatingMap.map_update_smul,
          algebraMap_smul, RingHom.id_apply]
      map_eq_zero_of_eq' := fun v i j hv hij ↦
        (ExteriorAlgebra.ιMulti B a).map_eq_zero_of_eq (φ u ∘ v)
          (i := i) (j := j) (congrArg (φ u) hv) hij }
  have hev_prod : ev0.compMultilinearMap (psiProd φ h a) = wedgeAlt.toMultilinearMap := by
    ext v
    exact psiProd_zero_apply φ h a v u
  have hmem : ω ∈ Submodule.span B' (Set.range (exteriorPower.ιMulti B' a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    change ev0 (psiAlt φ h a (exteriorPower.ιMulti B' a v)) = _
    rw [psiAlt, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      smul_apply, map_smul]
    have hcomp : ev0 (MultilinearMap.alternatization (psiProd φ h a) v) =
        (ev0.compAlternatingMap (MultilinearMap.alternatization (psiProd φ h a))) v := rfl
    rw [hcomp, ← LinearMap.compMultilinearMap_alternatization, hev_prod,
      AlternatingMap.coe_alternatization]
    simp only [smul_apply, Fintype.card_fin]
    have hfac : (a.factorial : k) ≠ 0 := nat_factorial_cast_ne_zero hk ha
    rw [← Nat.cast_smul_eq_nsmul B', ← map_natCast (algebraMap k B'), smul_smul, ← map_mul,
      inv_mul_cancel₀ hfac, map_one, one_smul]
    simp [wedgeAlt, exteriorWedgeMap_ιMulti]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul b' y _ hy => simp [hy]

lemma extAlgHom_psiAlt {C C' : Type u} [CommRing C] [CommRing C']
    [Algebra k C] [Algebra k C'] [Algebra C' C] [IsScalarTower k C' C]
    {S₁ S₂ : Type*}
    (g : B →ₐ[k] C) (g' : B' →ₐ[k] C')
    (hsq : ∀ b' : B', g (algebraMap B' B b') = algebraMap C' C (g' b'))
    (s : S₁ → S₂)
    (φ₁ : S₁ → (Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]))
    (h₁ : S₁ → S₁ → (Ω[B'⁄k] →ₗ[B'] B))
    (φ₂ : S₂ → (Ω[C'⁄k] →ₗ[C'] Ω[C⁄k]))
    (h₂ : S₂ → S₂ → (Ω[C'⁄k] →ₗ[C'] C))
    (hφ : ∀ u ω, kaehlerMapAlgHom g (φ₁ u ω) = φ₂ (s u) (kaehlerMapAlgHom g' ω))
    (hh : ∀ u v ω, g (h₁ u v ω) = h₂ (s u) (s v) (kaehlerMapAlgHom g' ω))
    (a : ℕ) (ω : ⋀[B']^a Ω[B'⁄k]) (r : ℕ) (σ : Fin (r + 1) → S₁) :
    extAlgHom g (psiAlt φ₁ h₁ a ω r σ) =
      psiAlt φ₂ h₂ a (extFormHom g' a ω) r (s ∘ σ) := by
  have hmem : ω ∈ Submodule.span B' (Set.range (exteriorPower.ιMulti B' a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [extFormHom_ιMulti, psiAlt_ιMulti, psiAlt_ιMulti]
    simp only [Pi.smul_apply, Finset.sum_apply]
    rw [← algebraMap_smul B (algebraMap k B' ((a.factorial : k)⁻¹)),
      ← algebraMap_smul C (algebraMap k C' ((a.factorial : k)⁻¹)),
      extAlgHom_smul, hsq, AlgHom.commutes, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    exact extAlgHom_psiProd g g' s φ₁ h₁ φ₂ h₂ hφ hh a (v ∘ π) r σ
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul b' y _ hy =>
    rw [extFormHom_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
      ← algebraMap_smul B b', ← algebraMap_smul C (g' b'), extAlgHom_smul, hsq, hy]
    rfl

end LocalPsi

end CechCartier

end AlgebraicGeometry.NoriConnectivityLefschetz
