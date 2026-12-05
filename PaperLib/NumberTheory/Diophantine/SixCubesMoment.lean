module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Six-Cubes Cubic Fourfold Forms, Special Subspaces, Densities, and Second-Moment Conjectures

Algebraic and analytic foundations for Diophantine second moments of $F_0(y) = y_0^3 + y_1^3 +
y_2^3$ and the six-variable cubic fourfold form $F(x) = F_0(y) - F_0(z)$, proved under standard
Lean axioms:

1. **Tuple splittings and cubic forms**: `Diophantine.firstThree`, `Diophantine.lastThree`,
   `Diophantine.appendThree`, `Diophantine.sumThreeCubes` ($F_0$), `Diophantine.sixCubesForm` ($F$).
2. **Special $3$-planes and involution classification**: `Diophantine.sixCubesSpecialSubspaces`
   ($\Upsilon$), `Diophantine.IsSixCubesSpecial`, `Diophantine.signedSixTuple`,
   `Diophantine.IsSignedPermPaired`, `Diophantine.isSixCubesSpecial_iff_isSignedPermPaired`,
   `Diophantine.isSignedPermPaired_iff_perm_or_pairZero`, and concrete witnesses.
3. **Smooth weight norms and clean weights**: `Diophantine.partialDerivCoord`,
   `Diophantine.iteratedPartialDeriv`, `Diophantine.multiPartialDeriv`,
   `Diophantine.multiIndicesLe`, `Diophantine.sobolevSupNorm`, `Diophantine.IsAnnularSupportBound`,
   `Diophantine.annularSupportBound`, and `Diophantine.IsCleanWeight`.
4. **Local densities, point counts, and Hardy--Littlewood--Hooley conjectures**:
   `Diophantine.sixCubesRealDensity`, `Diophantine.sixCubesPadicDensity`,
   `Diophantine.sixCubesSingularSeries`, `Diophantine.sixCubesPointCount`,
   `Diophantine.sixCubesSpecialCount`, `Diophantine.sixCubesHLHError`,
   `Diophantine.SixCubesSoftHLHConjecture`, and `Diophantine.SixCubesQuantitativeHLHConjecture`
   (after Hooley (1986), Franke--Manin--Tschinkel (1989), Peyre (1995), Vaughan--Wooley (1995),
   Heath-Brown (1998), Ghosh--Sarnak (2017), and Diaconu (2019)).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Diophantine

/-! ### 1. Tuple Splittings and Diagonal Cubic Forms -/

section CubicForms

/-- First three coordinates $(x_0, x_1, x_2)$ of a $6$-tuple $x : \mathrm{Fin}\,6 \to \alpha$. -/
def firstThree {α : Type*} (x : Fin 6 → α) : Fin 3 → α := fun i ↦ x (Fin.castAdd 3 i)

theorem firstThree_def {α : Type*} (x : Fin 6 → α) :
    firstThree x = fun i ↦ x (Fin.castAdd 3 i) := by rfl

@[simp, grind =] theorem firstThree_apply {α : Type*} (x : Fin 6 → α) (i : Fin 3) :
    firstThree x i = x (Fin.castAdd 3 i) := by rfl

/-- Last three coordinates $(x_3, x_4, x_5)$ of a $6$-tuple $x : \mathrm{Fin}\,6 \to \alpha$. -/
def lastThree {α : Type*} (x : Fin 6 → α) : Fin 3 → α := fun i ↦ x (i.addNat 3)

theorem lastThree_def {α : Type*} (x : Fin 6 → α) :
    lastThree x = fun i ↦ x (i.addNat 3) := by rfl

@[simp, grind =] theorem lastThree_apply {α : Type*} (x : Fin 6 → α) (i : Fin 3) :
    lastThree x i = x (i.addNat 3) := by rfl

/-- Concatenation $(y_0, y_1, y_2, z_0, z_1, z_2)$ of two $3$-tuples into a $6$-tuple. -/
def appendThree {α : Type*} (y z : Fin 3 → α) : Fin 6 → α := Fin.append y z

theorem appendThree_def {α : Type*} (y z : Fin 3 → α) : appendThree y z = Fin.append y z := by rfl

@[simp, grind =] theorem appendThree_castAdd {α : Type*} (y z : Fin 3 → α) (i : Fin 3) :
    appendThree y z (Fin.castAdd 3 i) = y i := Fin.append_left y z i

@[simp, grind =] theorem appendThree_addNat {α : Type*} (y z : Fin 3 → α) (i : Fin 3) :
    appendThree y z (i.addNat 3) = z i := by
  rw [appendThree_def]; simpa using Fin.append_right y z i

/-- Projecting the first three coordinates of `appendThree y z` recovers `y`. -/
@[simp, grind =] theorem firstThree_appendThree {α : Type*} (y z : Fin 3 → α) :
    firstThree (appendThree y z) = y := by ext i; simp

/-- Projecting the last three coordinates of `appendThree y z` recovers `z`. -/
@[simp, grind =] theorem lastThree_appendThree {α : Type*} (y z : Fin 3 → α) :
    lastThree (appendThree y z) = z := by ext i; simp

/-- Every $6$-tuple decomposes uniquely as `appendThree (firstThree x) (lastThree x)`. -/
@[simp, grind =] theorem appendThree_firstThree_lastThree {α : Type*} (x : Fin 6 → α) :
    appendThree (firstThree x) (lastThree x) = x := by
  ext k; exact Fin.addCases (m := 3) (n := 3)
    (motive := fun k ↦ appendThree (firstThree x) (lastThree x) k = x k)
    (fun i ↦ by simp) (fun i ↦ by simp) k

/-- The diagonal ternary cubic form $F_0(y) = y_0^3 + y_1^3 + y_2^3$. -/
def sumThreeCubes {R : Type*} [CommRing R] (y : Fin 3 → R) : R := y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3

theorem sumThreeCubes_def {R : Type*} [CommRing R] (y : Fin 3 → R) :
    sumThreeCubes y = y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 := by rfl

theorem sumThreeCubes_eq_sum {R : Type*} [CommRing R] (y : Fin 3 → R) :
    sumThreeCubes y = ∑ i : Fin 3, y i ^ 3 := by rw [sumThreeCubes_def, Fin.sum_univ_three]

@[simp, grind =] theorem sumThreeCubes_zero {R : Type*} [CommRing R] :
    sumThreeCubes (0 : Fin 3 → R) = 0 := by simp [sumThreeCubes_def]

@[simp, grind =] theorem sumThreeCubes_neg {R : Type*} [CommRing R] (y : Fin 3 → R) :
    sumThreeCubes (-y) = -sumThreeCubes y := by simp only [sumThreeCubes_def, Pi.neg_apply]; ring

/-- Ring homomorphisms commute with `sumThreeCubes`. -/
theorem map_sumThreeCubes {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (y : Fin 3 → R) :
    φ (sumThreeCubes y) = sumThreeCubes (fun i ↦ φ (y i)) := by simp [sumThreeCubes_def]

/-- Cubic homogeneity $F_0(c \cdot y) = c^3 F_0(y)$ of `sumThreeCubes`. -/
theorem sumThreeCubes_smul {R : Type*} [CommRing R] (c : R) (y : Fin 3 → R) :
    sumThreeCubes (c • y) = c ^ 3 * sumThreeCubes y := by
  simp only [sumThreeCubes_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Permutation invariance $F_0(y \circ \sigma) = F_0(y)$ of `sumThreeCubes` under $S_3$. -/
theorem sumThreeCubes_comp_perm {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → R) :
    sumThreeCubes (y ∘ σ) = sumThreeCubes y := by
  rw [sumThreeCubes_eq_sum, sumThreeCubes_eq_sum]; exact Equiv.sum_comp σ (fun i ↦ y i ^ 3)

/-- The six-variable cubic fourfold form $F(x) = F_0(y) - F_0(z)$ for $x = (y, z)$. -/
def sixCubesForm {R : Type*} [CommRing R] (x : Fin 6 → R) : R :=
  sumThreeCubes (firstThree x) - sumThreeCubes (lastThree x)

theorem sixCubesForm_def {R : Type*} [CommRing R] (x : Fin 6 → R) :
    sixCubesForm x = sumThreeCubes (firstThree x) - sumThreeCubes (lastThree x) := by rfl

@[simp, grind =] theorem sixCubesForm_appendThree {R : Type*} [CommRing R] (y z : Fin 3 → R) :
    sixCubesForm (appendThree y z) = sumThreeCubes y - sumThreeCubes z := by simp [sixCubesForm_def]

@[simp, grind =] theorem sixCubesForm_zero {R : Type*} [CommRing R] :
    sixCubesForm (0 : Fin 6 → R) = 0 := by simp [sixCubesForm_def, sumThreeCubes_def]

@[simp, grind =] theorem sixCubesForm_neg {R : Type*} [CommRing R] (x : Fin 6 → R) :
    sixCubesForm (-x) = -sixCubesForm x := by
  have hf : firstThree (-x) = -firstThree x := by rfl
  have hl : lastThree (-x) = -lastThree x := by rfl
  rw [sixCubesForm_def, hf, hl, sumThreeCubes_neg, sumThreeCubes_neg, sixCubesForm_def]; ring

/-- Ring homomorphisms commute with `sixCubesForm`. -/
theorem map_sixCubesForm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 6 → R) :
    φ (sixCubesForm x) = sixCubesForm (fun i ↦ φ (x i)) := by
  rw [sixCubesForm_def, map_sub, map_sumThreeCubes, map_sumThreeCubes, sixCubesForm_def]; rfl

/-- Cubic homogeneity $F(c \cdot x) = c^3 F(x)$ of `sixCubesForm`. -/
theorem sixCubesForm_smul {R : Type*} [CommRing R] (c : R) (x : Fin 6 → R) :
    sixCubesForm (c • x) = c ^ 3 * sixCubesForm x := by
  have hf : firstThree (c • x) = c • firstThree x := by rfl
  have hl : lastThree (c • x) = c • lastThree x := by rfl
  rw [sixCubesForm_def, hf, hl, sumThreeCubes_smul, sumThreeCubes_smul, sixCubesForm_def, mul_sub]

end CubicForms

/-! ### 2. Special $3$-Planes and Fixed-Point-Free Involution Classification -/

section SpecialSubspaces

/-- The family $\Upsilon$ of $3$-dimensional $\mathbb{Q}$-linear subspaces
$L \subseteq \mathbb{Q}^6$ on which `sixCubesForm` vanishes identically. -/
def sixCubesSpecialSubspaces : Set (Submodule ℚ (Fin 6 → ℚ)) :=
  {L | Module.finrank ℚ L = 3 ∧ ∀ v ∈ L, sixCubesForm v = 0}

theorem sixCubesSpecialSubspaces_def : sixCubesSpecialSubspaces =
    {L : Submodule ℚ (Fin 6 → ℚ) | Module.finrank ℚ L = 3 ∧ ∀ v ∈ L, sixCubesForm v = 0} := by rfl

@[simp, grind =] theorem mem_sixCubesSpecialSubspaces_iff {L : Submodule ℚ (Fin 6 → ℚ)} :
    L ∈ sixCubesSpecialSubspaces ↔ Module.finrank ℚ L = 3 ∧ ∀ v ∈ L, sixCubesForm v = 0 := by rfl

/-- An integral tuple $x \in \mathbb{Z}^6$ is *special* if its $\mathbb{Q}$-cast lies in the union
$\bigcup_{L \in \Upsilon} L$ of special $3$-planes. -/
def IsSixCubesSpecial (x : Fin 6 → ℤ) : Prop :=
  (fun i ↦ (x i : ℚ)) ∈ ⋃ L ∈ sixCubesSpecialSubspaces, (L : Set (Fin 6 → ℚ))

theorem isSixCubesSpecial_def (x : Fin 6 → ℤ) : IsSixCubesSpecial x =
    ((fun i ↦ (x i : ℚ)) ∈ ⋃ L ∈ sixCubesSpecialSubspaces, (L : Set (Fin 6 → ℚ))) := by rfl

@[simp, grind =] theorem isSixCubesSpecial_iff {x : Fin 6 → ℤ} :
    IsSixCubesSpecial x ↔ ∃ L ∈ sixCubesSpecialSubspaces, (fun i ↦ (x i : ℚ)) ∈ L := by
  simp [IsSixCubesSpecial]

/-- Every special integral tuple lies on the cubic fourfold $F(x) = 0$. -/
theorem IsSixCubesSpecial.sixCubesForm_eq_zero {x : Fin 6 → ℤ} (hx : IsSixCubesSpecial x) :
    sixCubesForm x = 0 := by
  obtain ⟨L, ⟨_, hL⟩, hxL⟩ := isSixCubesSpecial_iff.mp hx
  have hcast : ((sixCubesForm x : ℤ) : ℚ) = sixCubesForm (fun i ↦ (x i : ℚ)) :=
    map_sixCubesForm (Int.castRingHom ℚ) x
  exact_mod_cast hcast.trans (hL _ hxL)

/-- Signed $6$-tuple $(x_0, x_1, x_2, -x_3, -x_4, -x_5)$ converting $F(x)$ into a sum of six cubes.
-/
def signedSixTuple {R : Type*} [Neg R] (x : Fin 6 → R) : Fin 6 → R :=
  appendThree (firstThree x) (fun i ↦ -lastThree x i)

theorem signedSixTuple_def {R : Type*} [Neg R] (x : Fin 6 → R) :
    signedSixTuple x = appendThree (firstThree x) (fun i ↦ -lastThree x i) := by rfl

@[simp, grind =] theorem signedSixTuple_castAdd {R : Type*} [Neg R] (x : Fin 6 → R) (i : Fin 3) :
    signedSixTuple x (Fin.castAdd 3 i) = x (Fin.castAdd 3 i) := by simp [signedSixTuple_def]

@[simp, grind =] theorem signedSixTuple_addNat {R : Type*} [Neg R] (x : Fin 6 → R) (i : Fin 3) :
    signedSixTuple x (i.addNat 3) = -x (i.addNat 3) := by simp [signedSixTuple_def]

@[simp, grind =] theorem signedSixTuple_signedSixTuple {R : Type*} [InvolutiveNeg R]
    (x : Fin 6 → R) : signedSixTuple (signedSixTuple x) = x := by
  ext k; exact Fin.addCases (m := 3) (n := 3)
    (motive := fun k ↦ signedSixTuple (signedSixTuple x) k = x k)
    (fun i ↦ by simp) (fun i ↦ by simp) k

theorem sixCubesForm_eq_sum_signedSixTuple {R : Type*} [CommRing R] (x : Fin 6 → R) :
    sixCubesForm x = ∑ k : Fin 6, signedSixTuple x k ^ 3 := by
  rw [Fin.sum_univ_add (a := 3) (b := 3)]
  simp only [Fin.natAdd_eq_addNat, signedSixTuple_castAdd, signedSixTuple_addNat,
    sixCubesForm_def, sumThreeCubes_eq_sum, firstThree_apply, lastThree_apply]
  have hneg : (∑ i : Fin 3, (-x (i.addNat 3)) ^ 3) = -∑ i : Fin 3, x (i.addNat 3) ^ 3 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, sub_eq_add_neg]

private def signedSixLinearEquiv (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun := signedSixTuple
  invFun := signedSixTuple
  left_inv := signedSixTuple_signedSixTuple
  right_inv := signedSixTuple_signedSixTuple
  map_add' u v := by
    ext k; exact Fin.addCases (m := 3) (n := 3)
      (motive := fun k ↦ signedSixTuple (u + v) k = (signedSixTuple u + signedSixTuple v) k)
      (fun i ↦ by simp) (fun i ↦ by simp [neg_add_rev, add_comm]) k
  map_smul' c u := by
    ext k; exact Fin.addCases (m := 3) (n := 3)
      (motive := fun k ↦ signedSixTuple (c • u) k = (c • signedSixTuple u) k)
      (fun i ↦ by simp) (fun i ↦ by simp) k

/-- A $6$-tuple $x$ is *signed-permutation paired* if there exists a fixed-point-free involution
$\tau \in S_6$ such that `signedSixTuple x` sums to $0$ across every $\tau$-orbit. -/
def IsSignedPermPaired {R : Type*} [AddGroup R] (x : Fin 6 → R) : Prop :=
  ∃ τ : Equiv.Perm (Fin 6),
    (∀ i, τ i ≠ i) ∧ (∀ i, τ (τ i) = i) ∧ ∀ i, signedSixTuple x i + signedSixTuple x (τ i) = 0

theorem isSignedPermPaired_def {R : Type*} [AddGroup R] (x : Fin 6 → R) : IsSignedPermPaired x =
    (∃ τ : Equiv.Perm (Fin 6), (∀ i, τ i ≠ i) ∧ (∀ i, τ (τ i) = i) ∧
      ∀ i, signedSixTuple x i + signedSixTuple x (τ i) = 0) := by rfl

@[simp, grind =] theorem isSignedPermPaired_iff {R : Type*} [AddGroup R] {x : Fin 6 → R} :
    IsSignedPermPaired x ↔ ∃ τ : Equiv.Perm (Fin 6), (∀ i, τ i ≠ i) ∧ (∀ i, τ (τ i) = i) ∧
      ∀ i, signedSixTuple x i + signedSixTuple x (τ i) = 0 := by rfl

private lemma card_lt_of_fpf_involution (τ : Equiv.Perm (Fin 6))
    (hfp : ∀ i, τ i ≠ i) (hinv : ∀ i, τ (τ i) = i) :
    (Finset.univ.filter fun i : Fin 6 ↦ i < τ i).card = 3 := by
  set S := Finset.univ.filter fun i : Fin 6 ↦ i < τ i
  set T := Finset.univ.filter fun i : Fin 6 ↦ τ i < i
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun i hiS hiT ↦
    lt_asymm (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hiT).2
  have hunion : S ∪ T = Finset.univ := by
    ext i; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (lt_or_gt_of_ne (hfp i).symm) trivial
  have himg : T = S.image τ := by
    ext j; simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨τ j, by simpa [hinv j] using hj, hinv j⟩,
      fun ⟨i, hi, heq⟩ ↦ heq ▸ by simpa [hinv i] using hi⟩
  have hsum : S.card + T.card = 6 := by
    have h6 : (S ∪ T).card = 6 := by simp [hunion]
    rwa [Finset.card_union_of_disjoint hdisj] at h6
  have hTcard : T.card = S.card := by rw [himg, Finset.card_image_of_injective _ τ.injective]
  omega

private lemma exists_perm_injective_proj_of_finrank_three
    (L' : Submodule ℚ (Fin 6 → ℚ)) (hfin : Module.finrank ℚ L' = 3) :
    ∃ σ : Equiv.Perm (Fin 6),
      Function.Injective (fun w : L' ↦ fun i : Fin 3 ↦ w.1 (σ (Fin.castAdd 3 i))) := by
  let b : Module.Basis (Fin 3) ℚ L' := Module.finBasisOfFinrankEq ℚ L' hfin
  set v₀ : Fin 6 → ℚ := (b 0).1; set v₁ : Fin 6 → ℚ := (b 1).1; set v₂ : Fin 6 → ℚ := (b 2).1
  have hb_li : LinearIndependent ℚ b := b.linearIndependent
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 6, v₀ j₀ ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  set c₁₀ : ℚ := v₁ j₀ / v₀ j₀; set v₁' : Fin 6 → ℚ := v₁ - c₁₀ • v₀
  have hv₁'_j₀ : v₁' j₀ = 0 := by simp [v₁', c₁₀, div_mul_cancel₀ _ hj₀]
  have hv₁'_ne : v₁' ≠ 0 := fun h0 ↦ by
    have hrel : (-c₁₀) • b 0 + (1 : ℚ) • b 1 + (0 : ℚ) • b 2 = 0 := Subtype.ext <| funext fun k ↦ by
      have hk := congr_fun h0 k
      simp only [v₁', Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; linarith
    have hlin := Fintype.linearIndependent_iff.mp hb_li ![-c₁₀, 1, 0]
      (by simpa [Fin.sum_univ_three] using hrel) 1
    norm_num at hlin
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin 6, v₁' j₁ ≠ 0 := Function.ne_iff.mp hv₁'_ne
  have hj₁₀ : j₁ ≠ j₀ := fun h ↦ hj₁ (h ▸ hv₁'_j₀)
  set c₂₀ : ℚ := v₂ j₀ / v₀ j₀; set v₂a : Fin 6 → ℚ := v₂ - c₂₀ • v₀
  have hv₂a_j₀ : v₂a j₀ = 0 := by simp [v₂a, c₂₀, div_mul_cancel₀ _ hj₀]
  set c₂₁ : ℚ := v₂a j₁ / v₁' j₁; set v₂' : Fin 6 → ℚ := v₂a - c₂₁ • v₁'
  have hv₂'_j₀ : v₂' j₀ = 0 := by simp [v₂', hv₂a_j₀, hv₁'_j₀]
  have hv₂'_j₁ : v₂' j₁ = 0 := by simp [v₂', c₂₁, div_mul_cancel₀ _ hj₁]
  have hv₂'_ne : v₂' ≠ 0 := fun h0 ↦ by
    have hrel : (-(c₂₀ - c₂₁ * c₁₀)) • b 0 + (-c₂₁) • b 1 + (1 : ℚ) • b 2 = 0 :=
      Subtype.ext <| funext fun k ↦ by
        have hk : v₂ k - c₂₀ * v₀ k - c₂₁ * (v₁ k - c₁₀ * v₀ k) = 0 := congr_fun h0 k
        change -(c₂₀ - c₂₁ * c₁₀) * v₀ k + -c₂₁ * v₁ k + 1 * v₂ k = 0; linarith
    have hlin := Fintype.linearIndependent_iff.mp hb_li ![-(c₂₀ - c₂₁ * c₁₀), -c₂₁, 1]
      (by simpa [Fin.sum_univ_three] using hrel) 2
    norm_num at hlin
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin 6, v₂' j₂ ≠ 0 := Function.ne_iff.mp hv₂'_ne
  have hj₂₀ : j₂ ≠ j₀ := fun h ↦ hj₂ (h ▸ hv₂'_j₀)
  have hj₂₁ : j₂ ≠ j₁ := fun h ↦ hj₂ (h ▸ hv₂'_j₁)
  set S : Finset (Fin 6) := {j₀, j₁, j₂}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hj₂₁.symm]
    · simp [hj₁₀.symm, hj₂₀.symm]
  have hSccard : Sᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  let e₁ : Fin 3 ≃ {x // x ∈ S} := (Finset.equivFinOfCardEq hScard).symm
  let e₂ : Fin 3 ≃ {x // x ∈ Sᶜ} := (Finset.equivFinOfCardEq hSccard).symm
  let σFun : Fin 6 → Fin 6 := appendThree (fun i ↦ (e₁ i).1) (fun k ↦ (e₂ k).1)
  have hσ_inj : Function.Injective σFun := fun a b hab ↦
    Fin.addCases (m := 3) (n := 3) (motive := fun a ↦ σFun a = σFun b → a = b)
      (fun i₁ ↦ Fin.addCases (m := 3) (n := 3)
        (motive := fun b ↦ σFun (Fin.castAdd 3 i₁) = σFun b → Fin.castAdd 3 i₁ = b)
        (fun i₂ h ↦ congrArg (Fin.castAdd 3) (e₁.injective (Subtype.ext (by simpa [σFun] using h))))
        (fun k₂ h ↦ (Finset.mem_compl.mp
          ((by simpa [σFun] using h : (e₁ i₁).1 = (e₂ k₂).1) ▸ (e₂ k₂).2) (e₁ i₁).2).elim) b)
      (fun k₁ ↦ Fin.addCases (m := 3) (n := 3)
        (motive := fun b ↦ σFun (Fin.natAdd 3 k₁) = σFun b → Fin.natAdd 3 k₁ = b)
        (fun i₂ h ↦ (Finset.mem_compl.mp
          ((by simpa [σFun] using h.symm : (e₁ i₂).1 = (e₂ k₁).1) ▸ (e₂ k₁).2) (e₁ i₂).2).elim)
        (fun k₂ h ↦ by
          simp only [Fin.natAdd_eq_addNat] at h ⊢
          exact congrArg (·.addNat 3) (e₂.injective (Subtype.ext (by simpa [σFun] using h)))) b)
      a hab
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σ, fun w₁ w₂ hw ↦ ?_⟩
  have hmem_cast : ∀ r (hr : r ∈ S), σ (Fin.castAdd 3 (e₁.symm ⟨r, hr⟩)) = r :=
    fun r hr ↦ by simp [σ, σFun]
  suffices hzero : ∀ w : L', (∀ r ∈ S, w.1 r = 0) → w = 0 from
    sub_eq_zero.mp (hzero (w₁ - w₂) fun r hr ↦ by
      have hi := congr_fun hw (e₁.symm ⟨r, hr⟩)
      dsimp only at hi; rw [hmem_cast r hr] at hi; exact sub_eq_zero.mpr hi)
  intro w hw0
  set α := b.repr w; set d₂ : ℚ := α 2
  set d₁ : ℚ := α 1 + α 2 * c₂₁; set d₀ : ℚ := α 0 + α 1 * c₁₀ + α 2 * c₂₀
  have hw_tri : ∀ k : Fin 6, w.1 k = d₀ * v₀ k + d₁ * v₁' k + d₂ * v₂' k := fun k ↦ by
    have hk : w.1 k = α 0 * v₀ k + α 1 * v₁ k + α 2 * v₂ k := by
      conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_three]
      simp [v₀, v₁, v₂, α]
    have hv₁k : v₁' k = v₁ k - c₁₀ * v₀ k := rfl
    have hv₂k : v₂' k = v₂ k - c₂₀ * v₀ k - c₂₁ * v₁' k := rfl
    rw [hk]; simp only [d₀, d₁, d₂, hv₂k, hv₁k]; ring
  have hd₀ : d₀ = 0 := by
    have h0 := hw0 j₀ (by simp [S]); rw [hw_tri j₀, hv₁'_j₀, hv₂'_j₀] at h0
    exact (mul_eq_zero.mp (by linarith : d₀ * v₀ j₀ = 0)).resolve_right hj₀
  have hd₁ : d₁ = 0 := by
    have h1 := hw0 j₁ (by simp [S]); rw [hw_tri j₁, hd₀, hv₂'_j₁] at h1
    exact (mul_eq_zero.mp (by linarith : d₁ * v₁' j₁ = 0)).resolve_right hj₁
  have hd₂ : d₂ = 0 := by
    have h2 := hw0 j₂ (by simp [S]); rw [hw_tri j₂, hd₀, hd₁] at h2
    exact (mul_eq_zero.mp (by linarith : d₂ * v₂' j₂ = 0)).resolve_right hj₂
  exact Subtype.ext (funext fun k ↦ by simp [hw_tri k, hd₀, hd₁, hd₂])

private lemma rat_cube_add_one_eq_zero {c : ℚ} (hc : 1 + c ^ 3 = 0) : c = -1 := by
  have hfac : (c + 1) * ((2 * c - 1) ^ 2 + 3) = 0 := by linarith
  linarith [(mul_eq_zero.mp hfac).resolve_right (by linarith [sq_nonneg (2 * c - 1)])]

private lemma cubic_second_diff_identity (x y : ℚ) :
    8 * ((x + y) ^ 3 - (x - y) ^ 3) - ((x + 2 * y) ^ 3 - (x - 2 * y) ^ 3) =
      36 * y * x ^ 2 := by ring

/-- Rational classification of special points: $v \in \mathbb{Q}^6$ lies in a $3$-dimensional
subspace $L \in \Upsilon$ if and only if $v$ is signed-permutation paired. -/
theorem exists_mem_sixCubesSpecialSubspaces_iff_isSignedPermPaired (v : Fin 6 → ℚ) :
    (∃ L ∈ sixCubesSpecialSubspaces, v ∈ L) ↔ IsSignedPermPaired v := by
  constructor
  · rintro ⟨L, ⟨hfinL, hcubeL⟩, hvL⟩
    set L' : Submodule ℚ (Fin 6 → ℚ) := L.map (signedSixLinearEquiv ℚ).toLinearMap
    have hfinL' : Module.finrank ℚ L' = 3 := hfinL ▸ (signedSixLinearEquiv ℚ).finrank_map_eq L
    have hcubeL' : ∀ w ∈ L', ∑ r : Fin 6, w r ^ 3 = 0 := by
      rintro w ⟨x, hxL, rfl⟩; exact (sixCubesForm_eq_sum_signedSixTuple x).symm.trans (hcubeL x hxL)
    have hwv : signedSixTuple v ∈ L' := ⟨v, hvL, rfl⟩
    obtain ⟨σ, hproj_inj⟩ := exists_perm_injective_proj_of_finrank_three L' hfinL'
    let proj : L' →ₗ[ℚ] (Fin 3 → ℚ) :=
      { toFun := fun w i ↦ w.1 (σ (Fin.castAdd 3 i))
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eL : L' ≃ₗ[ℚ] (Fin 3 → ℚ) := LinearEquiv.ofBijective proj
      ⟨hproj_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [hfinL'])).mp hproj_inj⟩
    let ℓ : Fin 3 → ((Fin 3 → ℚ) →ₗ[ℚ] ℚ) := fun k ↦
      { toFun := fun u ↦ (eL.symm u).1 (σ (k.addNat 3))
        map_add' := fun _ _ ↦ by simp [map_add], map_smul' := fun _ _ ↦ by simp [map_smul] }
    have heL_cast : ∀ (u : Fin 3 → ℚ) (i : Fin 3),
        (eL.symm u).1 (σ (Fin.castAdd 3 i)) = u i := fun u i ↦ congr_fun (eL.apply_symm_apply u) i
    have hP : ∀ u : Fin 3 → ℚ, (∑ j : Fin 3, u j ^ 3) + (∑ k : Fin 3, (ℓ k u) ^ 3) = 0 := fun u ↦ by
      have hsum := hcubeL' (eL.symm u).1 (eL.symm u).2
      rw [← Equiv.sum_comp σ (fun r ↦ (eL.symm u).1 r ^ 3),
        Fin.sum_univ_add (a := 3) (b := 3)] at hsum
      simp only [Fin.natAdd_eq_addNat, heL_cast] at hsum; exact hsum
    set a : Fin 3 → Fin 3 → ℚ := fun k i ↦ ℓ k (Pi.single i 1)
    have hquad : ∀ (u : Fin 3 → ℚ) (i : Fin 3),
        u i ^ 2 + ∑ k : Fin 3, a k i * (ℓ k u) ^ 2 = 0 := fun u i ↦ by
      classical
      set ei : Fin 3 → ℚ := Pi.single i 1
      have h1 := hP (u + ei); have h2 := hP (u - ei)
      have h3 := hP (u + (2 : ℚ) • ei); have h4 := hP (u - (2 : ℚ) • ei)
      have hfirst :
          8 * ((∑ j : Fin 3, (u + ei) j ^ 3) - ∑ j : Fin 3, (u - ei) j ^ 3) -
            ((∑ j : Fin 3, (u + (2 : ℚ) • ei) j ^ 3) -
              ∑ j : Fin 3, (u - (2 : ℚ) • ei) j ^ 3) = 36 * u i ^ 2 := by
        calc _ = ∑ j : Fin 3, 36 * ei j * u j ^ 2 := by
              simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Pi.add_apply, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun j _ ↦ cubic_second_diff_identity (u j) (ei j)
          _ = 36 * u i ^ 2 := by simp [ei, Pi.single_apply]
      have hsecond :
          8 * ((∑ k : Fin 3, (ℓ k (u + ei)) ^ 3) - ∑ k : Fin 3, (ℓ k (u - ei)) ^ 3) -
            ((∑ k : Fin 3, (ℓ k (u + (2 : ℚ) • ei)) ^ 3) -
              ∑ k : Fin 3, (ℓ k (u - (2 : ℚ) • ei)) ^ 3) =
            36 * ∑ k : Fin 3, a k i * (ℓ k u) ^ 2 := by
        calc _ = ∑ k : Fin 3, 36 * (a k i * (ℓ k u) ^ 2) := by
              simp only [map_add, map_sub, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib,
                Finset.mul_sum, a, ei]
              exact Finset.sum_congr rfl fun k _ ↦ by
                simpa [mul_assoc] using cubic_second_diff_identity (ℓ k u) (a k i)
          _ = 36 * ∑ k : Fin 3, a k i * (ℓ k u) ^ 2 := by rw [Finset.mul_sum]
      linarith
    let Lmap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
      { toFun := fun u k ↦ ℓ k u
        map_add' := fun _ _ ↦ by ext k; simp, map_smul' := fun _ _ ↦ by ext k; simp }
    have hLmap_inj : Function.Injective Lmap := fun u₁ u₂ hu ↦ by
      have hdiff : ∀ k : Fin 3, ℓ k (u₁ - u₂) = 0 := fun k ↦ by
        simpa [Lmap, sub_eq_zero] using congr_fun hu k
      ext i; simpa only [hdiff, sq, mul_zero, Finset.sum_const_zero, add_zero, mul_self_eq_zero,
        Pi.sub_apply, sub_eq_zero] using hquad (u₁ - u₂) i
    have hLmap_surj : Function.Surjective Lmap := LinearMap.injective_iff_surjective.mp hLmap_inj
    have hrow_orth : ∀ (k₀ i j : Fin 3), i ≠ j → a k₀ i * a k₀ j = 0 := fun k₀ i j hij ↦ by
      classical
      set ek₀ : Fin 3 → ℚ := Pi.single k₀ 1
      obtain ⟨u, hu⟩ := hLmap_surj ek₀
      have hℓu : ∀ k : Fin 3, ℓ k u = ek₀ k := fun k ↦ congr_fun hu k
      set ej : Fin 3 → ℚ := Pi.single j 1
      have hq1 := hquad (u + ej) i; have hq2 := hquad u i; have hq3 := hquad ej i
      have heji : ej i = 0 := Pi.single_eq_of_ne hij 1
      have hpol : ∑ k : Fin 3, 2 * a k i * a k j * ℓ k u = 0 := by
        have hstep :
            ((u + ej) i ^ 2 + ∑ k : Fin 3, a k i * (ℓ k (u + ej)) ^ 2) -
              (u i ^ 2 + ∑ k : Fin 3, a k i * (ℓ k u) ^ 2) -
              (ej i ^ 2 + ∑ k : Fin 3, a k i * (ℓ k ej) ^ 2) =
              ∑ k : Fin 3, 2 * a k i * a k j * ℓ k u := by
          simp only [Pi.add_apply, heji, add_zero, zero_pow (by decide : 2 ≠ 0), map_add, ej, a,
            Fin.sum_univ_three]; ring
        linarith
      simp only [hℓu, ek₀, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hpol; linarith
    have hℓ_expand : ∀ (k : Fin 3) (u : Fin 3 → ℚ), ℓ k u = ∑ i : Fin 3, u i * a k i := fun k u ↦ by
      classical
      have hu_eq : u = ∑ i : Fin 3, u i • Pi.single i (1 : ℚ) := by ext j; simp [Pi.single_apply]
      conv_lhs => rw [hu_eq]
      simp [map_sum, map_smul, a]
    have hrow_ne : ∀ k₀ : Fin 3, ∃ i : Fin 3, a k₀ i ≠ 0 := fun k₀ ↦ by
      by_contra! hall
      obtain ⟨u, hu⟩ := hLmap_surj (Pi.single k₀ 1)
      have hk₀ : ℓ k₀ u = 1 := by simpa [Lmap] using congr_fun hu k₀
      rw [hℓ_expand] at hk₀; simp [hall] at hk₀
    let πFun : Fin 3 → Fin 3 := fun k₀ ↦ Classical.choose (hrow_ne k₀)
    have hπ_spec : ∀ k₀ : Fin 3, a k₀ (πFun k₀) ≠ 0 := fun k₀ ↦ Classical.choose_spec (hrow_ne k₀)
    have hℓ_monomial : ∀ (k : Fin 3) (u : Fin 3 → ℚ), ℓ k u = a k (πFun k) * u (πFun k) :=
      fun k u ↦ by
        rw [hℓ_expand, Finset.sum_eq_single (πFun k)]
        · ring
        · intro i _ hi
          simp [(mul_eq_zero.mp (hrow_orth k (πFun k) i hi.symm)).resolve_left (hπ_spec k)]
        · simp
    have hπ_inj : Function.Injective πFun := fun k₁ k₂ hk12 ↦ by
      by_contra hk_ne
      obtain ⟨u, hu⟩ := hLmap_surj (Pi.single k₁ 1)
      have hu1 : ℓ k₁ u = 1 := by simpa [Lmap] using congr_fun hu k₁
      have hu2 : ℓ k₂ u = 0 := by
        simpa [Lmap, Pi.single_eq_of_ne (Ne.symm hk_ne)] using congr_fun hu k₂
      rw [hℓ_monomial] at hu1 hu2
      have hup : u (πFun k₁) ≠ 0 := fun h0 ↦ by simp [h0] at hu1
      rw [hk12] at hup; exact (mul_eq_zero.mp hu2).elim (hπ_spec k₂) hup
    let πEquiv : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
    have hℓ_neg : ∀ (k : Fin 3) (u : Fin 3 → ℚ), ℓ k u = -u (πEquiv k) := fun k₀ u ↦ by
      have ha_neg : a k₀ (πEquiv k₀) = -1 := by
        classical
        set ek : Fin 3 → ℚ := Pi.single (πEquiv k₀) 1
        have hPj := hP ek
        have h1 : (∑ j : Fin 3, ek j ^ 3) = 1 := by simp [ek, Pi.single_apply]
        have h2 : (∑ k : Fin 3, (ℓ k ek) ^ 3) = a k₀ (πEquiv k₀) ^ 3 :=
          (Finset.sum_eq_single k₀
            (fun k _ hk ↦ by
              have hne : πFun k ≠ πEquiv k₀ := fun h ↦ hk (hπ_inj h)
              simp [hℓ_monomial, ek, Pi.single_eq_of_ne hne])
            (fun h ↦ (h (Finset.mem_univ k₀)).elim)).trans
            (by
              have hself : ℓ k₀ ek = a k₀ (πEquiv k₀) := by
                simpa [ek, πEquiv] using hℓ_monomial k₀ ek
              rw [hself])
        rw [h1, h2] at hPj; exact rat_cube_add_one_eq_zero hPj
      have hm : ℓ k₀ u = a k₀ (πEquiv k₀) * u (πEquiv k₀) := hℓ_monomial k₀ u
      rw [hm, ha_neg, neg_one_mul]
    let τ₀Fun : Fin 6 → Fin 6 :=
      appendThree (fun i ↦ (πEquiv.symm i).addNat 3) (fun k ↦ Fin.castAdd 3 (πEquiv k))
    have hτ₀_inv : ∀ s : Fin 6, τ₀Fun (τ₀Fun s) = s := fun s ↦
      Fin.addCases (m := 3) (n := 3) (motive := fun s ↦ τ₀Fun (τ₀Fun s) = s)
        (fun i ↦ by simp [τ₀Fun]) (fun k ↦ by simp [τ₀Fun]) s
    have hτ₀_fp : ∀ s : Fin 6, τ₀Fun s ≠ s := fun s ↦
      Fin.addCases (m := 3) (n := 3) (motive := fun s ↦ τ₀Fun s ≠ s)
        (fun i h ↦ by have hv := congrArg Fin.val h; simp [τ₀Fun] at hv; omega)
        (fun k h ↦ by have hv := congrArg Fin.val h; simp [τ₀Fun] at hv; omega) s
    let τ₀ : Equiv.Perm (Fin 6) :=
      { toFun := τ₀Fun, invFun := τ₀Fun, left_inv := hτ₀_inv, right_inv := hτ₀_inv }
    let τ : Equiv.Perm (Fin 6) := σ * τ₀ * σ⁻¹
    refine ⟨τ, fun r hr ↦ hτ₀_fp (σ.symm r)
      (σ.injective (by simpa [τ, τ₀, Equiv.Perm.mul_apply] using hr)),
      fun r ↦ by simp [τ, Equiv.Perm.mul_apply, τ₀, hτ₀_inv], fun r ↦ ?_⟩
    set wSub : L' := ⟨signedSixTuple v, hwv⟩; set u : Fin 3 → ℚ := eL wSub
    have hwSub_eq : eL.symm u = wSub := eL.symm_apply_apply wSub
    obtain ⟨s, rfl⟩ := σ.surjective r
    have hτ_apply : τ (σ s) = σ (τ₀ s) := by simp [τ, Equiv.Perm.mul_apply]
    rw [hτ_apply]
    refine Fin.addCases (m := 3) (n := 3)
      (motive := fun s ↦ signedSixTuple v (σ s) + signedSixTuple v (σ (τ₀ s)) = 0) ?_ ?_ s
    · intro i
      have h1 : signedSixTuple v (σ (Fin.castAdd 3 i)) = u i := by
        have := heL_cast u i; rwa [hwSub_eq] at this
      have h2 : signedSixTuple v (σ ((πEquiv.symm i).addNat 3)) = -u i := by
        have hℓi := hℓ_neg (πEquiv.symm i) u; simp only [Equiv.apply_symm_apply] at hℓi
        change (eL.symm u).1 (σ ((πEquiv.symm i).addNat 3)) = -u i at hℓi; rwa [hwSub_eq] at hℓi
      have hτ₀_cast : τ₀ (Fin.castAdd 3 i) = (πEquiv.symm i).addNat 3 := by simp [τ₀, τ₀Fun]
      rw [hτ₀_cast, h1, h2, add_neg_cancel]
    · intro k
      have h1 : signedSixTuple v (σ (k.addNat 3)) = -u (πEquiv k) := by
        have hℓk := hℓ_neg k u
        change (eL.symm u).1 (σ (k.addNat 3)) = -u (πEquiv k) at hℓk; rwa [hwSub_eq] at hℓk
      have h2 : signedSixTuple v (σ (Fin.castAdd 3 (πEquiv k))) = u (πEquiv k) := by
        have := heL_cast u (πEquiv k); rwa [hwSub_eq] at this
      have hτ₀_add : τ₀ (k.addNat 3) = Fin.castAdd 3 (πEquiv k) := by simp [τ₀, τ₀Fun]
      simp only [Fin.natAdd_eq_addNat, hτ₀_add, h1, h2, neg_add_cancel]
  · rintro ⟨τ, hfp, hinv, hv⟩
    classical
    have hScard := card_lt_of_fpf_involution τ hfp hinv
    set S := Finset.univ.filter fun i : Fin 6 ↦ i < τ i
    let e : Fin 3 ≃ {i : Fin 6 // i ∈ S} := (Finset.equivFinOfCardEq hScard).symm
    let basisVec : Fin 3 → (Fin 6 → ℚ) := fun j ↦
      Pi.single (e j).1 (1 : ℚ) - Pi.single (τ (e j).1) (1 : ℚ)
    let φ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
      ∑ j : Fin 3, (LinearMap.proj j : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).smulRight (basisVec j)
    have hφ_apply : ∀ (u : Fin 3 → ℚ) (k : Fin 6), φ u k = ∑ j : Fin 3, u j * basisVec j k :=
      fun u k ↦ by simp [φ, LinearMap.sum_apply]
    have he_mem : ∀ j : Fin 3, (e j).1 < τ (e j).1 := fun j ↦ (Finset.mem_filter.mp (e j).2).2
    have hφ_on_e : ∀ (u : Fin 3 → ℚ) (j₀ : Fin 3), φ u (e j₀).1 = u j₀ := fun u j₀ ↦ by
      rw [hφ_apply, Finset.sum_eq_single j₀]
      · simp [basisVec, Pi.single_eq_of_ne (hfp (e j₀).1).symm]
      · intro j _ hj
        have h1 : (e j₀).1 ≠ (e j).1 := fun h ↦ hj (e.injective (Subtype.ext h.symm))
        have h2 : (e j₀).1 ≠ τ (e j).1 := fun h ↦ by
          have hlt := he_mem j₀; rw [h, hinv] at hlt; exact lt_asymm (he_mem j) hlt
        simp [basisVec, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      · simp
    have hφ_inj : Function.Injective φ := fun u₁ u₂ hu ↦ funext fun j₀ ↦ by
      rw [← hφ_on_e u₁ j₀, ← hφ_on_e u₂ j₀, hu]
    have hφ_anti : ∀ (u : Fin 3 → ℚ) (k : Fin 6), φ u (τ k) = -φ u k := fun u k ↦ by
      rw [hφ_apply, hφ_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbv : basisVec j (τ k) = -basisVec j k := by
        simp only [basisVec, Pi.sub_apply, Pi.single_apply]
        have h1 : τ k = (e j).1 ↔ k = τ (e j).1 :=
          ⟨fun h ↦ by rw [← h, hinv], fun h ↦ by rw [h, hinv]⟩
        simp only [h1, τ.injective.eq_iff]; ring
      rw [hbv, mul_neg]
    have hφ_cube : ∀ u : Fin 3 → ℚ, ∑ k : Fin 6, φ u k ^ 3 = 0 := fun u ↦ by
      have hsym : ∑ k : Fin 6, φ u k ^ 3 = -∑ k : Fin 6, φ u k ^ 3 :=
        calc ∑ k : Fin 6, φ u k ^ 3 = ∑ k : Fin 6, φ u (τ k) ^ 3 :=
              (Equiv.sum_comp τ (fun k ↦ φ u k ^ 3)).symm
          _ = ∑ k : Fin 6, (-φ u k) ^ 3 := Finset.sum_congr rfl fun k _ ↦ by rw [hφ_anti]
          _ = -∑ k : Fin 6, φ u k ^ 3 := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hw_range : signedSixTuple v ∈ LinearMap.range φ := by
      refine ⟨fun j ↦ signedSixTuple v (e j).1, funext fun k ↦ ?_⟩
      by_cases hk : k < τ k
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        set j₀ := e.symm ⟨k, hkS⟩
        have hj₀ : (e j₀).1 = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hkS⟩)
        simpa [hj₀] using hφ_on_e (fun j ↦ signedSixTuple v (e j).1) j₀
      · have hkgt : τ k < k := (lt_or_gt_of_ne (hfp k).symm).resolve_left hk
        have hτkS : τ k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hinv k]⟩
        set j₀ := e.symm ⟨τ k, hτkS⟩
        have hj₀ : (e j₀).1 = τ k := congrArg Subtype.val (e.apply_symm_apply ⟨τ k, hτkS⟩)
        have hval := hφ_on_e (fun j ↦ signedSixTuple v (e j).1) j₀
        rw [hj₀, hφ_anti] at hval; linarith [hv k]
    set L : Submodule ℚ (Fin 6 → ℚ) :=
      (LinearMap.range φ).map (signedSixLinearEquiv ℚ).symm.toLinearMap
    refine ⟨L, ⟨?_, ?_⟩, ⟨signedSixTuple v, hw_range, signedSixTuple_signedSixTuple v⟩⟩
    · rw [(signedSixLinearEquiv ℚ).symm.finrank_map_eq (LinearMap.range φ),
        LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fin_fun]
    · rintro x ⟨w, ⟨u, rfl⟩, rfl⟩
      have hss : signedSixTuple ((signedSixLinearEquiv ℚ).symm.toLinearMap (φ u)) = φ u :=
        signedSixTuple_signedSixTuple (φ u)
      rw [sixCubesForm_eq_sum_signedSixTuple, hss]; exact hφ_cube u

/-- Exact characterization of special integral tuples $x \in \mathbb{Z}^6$: $x$ lies in the union
of special $3$-planes $L \in \Upsilon$ if and only if $x$ is signed-permutation paired. -/
theorem isSixCubesSpecial_iff_isSignedPermPaired (x : Fin 6 → ℤ) :
    IsSixCubesSpecial x ↔ IsSignedPermPaired x := by
  rw [isSixCubesSpecial_iff, exists_mem_sixCubesSpecialSubspaces_iff_isSignedPermPaired]
  simp only [isSignedPermPaired_iff]
  refine exists_congr fun τ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hcast : ∀ r : Fin 6,
      signedSixTuple (fun i ↦ (x i : ℚ)) r = ((signedSixTuple x r : ℤ) : ℚ) := fun r ↦
    Fin.addCases (m := 3) (n := 3)
      (motive := fun r ↦ signedSixTuple (fun i ↦ (x i : ℚ)) r = ((signedSixTuple x r : ℤ) : ℚ))
      (fun i ↦ by simp) (fun i ↦ by simp) r
  rw [hcast k, hcast (τ k), ← Int.cast_add, Int.cast_eq_zero]

private lemma exists_perm_fin_three_of_ne {i₀ i₁ : Fin 3} (h01 : i₀ ≠ i₁) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i₀ ∧ σ 1 = i₁ := by
  have hcard : ({i₀, i₁}ᶜ : Finset (Fin 3)).card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair h01]
  obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp hcard
  have hi₂_mem : i₂ ∈ ({i₀, i₁}ᶜ : Finset (Fin 3)) := by simp [hi₂]
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi₂_mem
  obtain ⟨hi₂0, hi₂1⟩ : i₂ ≠ i₀ ∧ i₂ ≠ i₁ := hi₂_mem
  let f : Fin 3 → Fin 3 := ![i₀, i₁, i₂]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact (h01 (by simpa [f] using hab)).elim
      | exact (h01.symm (by simpa [f] using hab)).elim
      | exact (hi₂0 (by simpa [f] using hab)).elim
      | exact (hi₂0.symm (by simpa [f] using hab)).elim
      | exact (hi₂1 (by simpa [f] using hab)).elim
      | exact (hi₂1.symm (by simpa [f] using hab)).elim
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), rfl, rfl⟩

/-- Decomposition of `IsSignedPermPaired x` into either an $S_3$-permutation matching
`firstThree x` with `lastThree x`, or opposite-pair cancellations within both halves plus equality
of the remaining coordinate. -/
theorem isSignedPermPaired_iff_perm_or_pairZero {R : Type*} [AddCommGroup R] (x : Fin 6 → R) :
    IsSignedPermPaired x ↔
      (∃ σ : Equiv.Perm (Fin 3), ∀ i, firstThree x i = lastThree x (σ i)) ∨
        ∃ σ₁ σ₂ : Equiv.Perm (Fin 3),
          firstThree x (σ₁ 0) + firstThree x (σ₁ 1) = 0 ∧
            lastThree x (σ₂ 0) + lastThree x (σ₂ 1) = 0 ∧
            firstThree x (σ₁ 2) = lastThree x (σ₂ 2) := by
  constructor
  · rintro ⟨τ, hfp, hinv, hx⟩
    by_cases hall : ∀ i : Fin 3, ∃ k : Fin 3, τ (Fin.castAdd 3 i) = k.addNat 3
    · left
      let σFun : Fin 3 → Fin 3 := fun i ↦ Classical.choose (hall i)
      have hσ_spec : ∀ i : Fin 3, τ (Fin.castAdd 3 i) = (σFun i).addNat 3 :=
        fun i ↦ Classical.choose_spec (hall i)
      have hσ_inj : Function.Injective σFun := fun i₁ i₂ h12 ↦
        Fin.castAdd_injective 3 3 (τ.injective ((hσ_spec i₁).trans (h12 ▸ (hσ_spec i₂).symm)))
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
      refine ⟨σ, fun i ↦ ?_⟩
      have hxi := hx (Fin.castAdd 3 i); rw [hσ_spec i] at hxi
      simp only [signedSixTuple_castAdd, signedSixTuple_addNat] at hxi
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, σ] using hxi)
    · right; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin 3, τ (Fin.castAdd 3 i₀) = Fin.castAdd 3 i₁ :=
        Fin.addCases (m := 3) (n := 3)
          (motive := fun r ↦ τ (Fin.castAdd 3 i₀) = r → ∃ i₁, r = Fin.castAdd 3 i₁)
          (fun i₁ _ ↦ ⟨i₁, rfl⟩) (fun k hk ↦ (hi₀ k (by simpa using hk)).elim)
          (τ (Fin.castAdd 3 i₀)) rfl
      have h01 : i₀ ≠ i₁ := fun h ↦ hfp (Fin.castAdd 3 i₀) (by rw [hi₁, h])
      obtain ⟨σ₁, hσ₁0, hσ₁1⟩ := exists_perm_fin_three_of_ne h01
      set i₂ := σ₁ 2
      have hi₂0 : i₂ ≠ i₀ := hσ₁0 ▸ σ₁.injective.ne (by decide)
      have hi₂1 : i₂ ≠ i₁ := hσ₁1 ▸ σ₁.injective.ne (by decide)
      have hτi₁ : τ (Fin.castAdd 3 i₁) = Fin.castAdd 3 i₀ := by rw [← hi₁, hinv]
      obtain ⟨k₂, hk₂⟩ : ∃ k₂ : Fin 3, τ (Fin.castAdd 3 i₂) = k₂.addNat 3 := by
        refine Fin.addCases (m := 3) (n := 3)
          (motive := fun r ↦ τ (Fin.castAdd 3 i₂) = r → ∃ k₂, r = k₂.addNat 3)
          ?_ (fun k₂ _ ↦ ⟨k₂, by simp⟩) (τ (Fin.castAdd 3 i₂)) rfl
        intro j hj; obtain ⟨m, rfl⟩ := σ₁.surjective j; fin_cases m
        · exact (hi₂1 (Fin.castAdd_injective 3 3
            (τ.injective (hj.trans (hσ₁0 ▸ hτi₁.symm))))).elim
        · exact (hi₂0 (Fin.castAdd_injective 3 3
            (τ.injective (hj.trans (hσ₁1 ▸ hi₁.symm))))).elim
        · exact (hfp (Fin.castAdd 3 i₂) hj).elim
      have hcard_k : ({k₂}ᶜ : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      obtain ⟨k₀, k₁, hk01, hpair⟩ := Finset.card_eq_two.mp hcard_k
      have hk₀ : k₀ ≠ k₂ := by simpa using (by simp [hpair] : k₀ ∈ ({k₂}ᶜ : Finset (Fin 3)))
      have hk₁ : k₁ ≠ k₂ := by simpa using (by simp [hpair] : k₁ ∈ ({k₂}ᶜ : Finset (Fin 3)))
      obtain ⟨σ₂, hσ₂0, hσ₂1⟩ := exists_perm_fin_three_of_ne hk01
      have hσ₂2 : σ₂ 2 = k₂ := by
        obtain ⟨m, hm⟩ := σ₂.surjective k₂; fin_cases m
        · exact (hk₀ (hσ₂0.symm.trans hm)).elim
        · exact (hk₁ (hσ₂1.symm.trans hm)).elim
        · exact hm
      have hτk₂ : τ (k₂.addNat 3) = Fin.castAdd 3 i₂ := by rw [← hk₂, hinv]
      have hne_cast_add : ∀ (a b : Fin 3), a.addNat 3 ≠ Fin.castAdd 3 b := fun a b h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      have hτk₀ : τ (k₀.addNat 3) = k₁.addNat 3 := by
        refine Fin.addCases (m := 3) (n := 3)
          (motive := fun r ↦ τ (k₀.addNat 3) = r → r = k₁.addNat 3) ?_ ?_ (τ (k₀.addNat 3)) rfl
        · intro j hj; obtain ⟨m, rfl⟩ := σ₁.surjective j; fin_cases m
          · exact (hne_cast_add k₀ i₁ (τ.injective (hj.trans (hσ₁0 ▸ hτi₁.symm)))).elim
          · exact (hne_cast_add k₀ i₀ (τ.injective (hj.trans (hσ₁1 ▸ hi₁.symm)))).elim
          · have heq := τ.injective (hj.trans hτk₂.symm)
            exact (hk₀ (Fin.ext (by
              have hv := congrArg Fin.val heq; simp only [Fin.val_addNat] at hv; omega))).elim
        · intro k hk; simp only [Fin.natAdd_eq_addNat] at hk ⊢
          obtain ⟨m, rfl⟩ := σ₂.surjective k; fin_cases m
          · exact (hfp (k₀.addNat 3) (hk.trans (congrArg (·.addNat 3) hσ₂0))).elim
          · exact congrArg (·.addNat 3) hσ₂1
          · exact (hne_cast_add k₀ i₂ (τ.injective (hk.trans (hσ₂2 ▸ hk₂.symm)))).elim
      refine ⟨σ₁, σ₂, ?_, ?_, ?_⟩
      · have h1 := hx (Fin.castAdd 3 i₀); rw [hi₁] at h1; simpa [hσ₁0, hσ₁1] using h1
      · have h2 := hx (k₀.addNat 3); rw [hτk₀] at h2
        simp only [signedSixTuple_addNat] at h2; simp only [lastThree_apply, hσ₂0, hσ₂1]
        exact neg_eq_zero.mp (by simpa [neg_add_rev, add_comm] using h2)
      · have h3 := hx (Fin.castAdd 3 i₂); rw [hk₂] at h3
        simp only [signedSixTuple_castAdd, signedSixTuple_addNat, firstThree_apply, lastThree_apply,
          hσ₂2] at h3 ⊢
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, i₂] using h3)
  · rintro (⟨σ, hσ⟩ | ⟨σ₁, σ₂, hy01, hz01, hyz2⟩)
    · let τFun : Fin 6 → Fin 6 :=
        appendThree (fun i ↦ (σ i).addNat 3) (fun k ↦ Fin.castAdd 3 (σ.symm k))
      have hτ_inv : ∀ r : Fin 6, τFun (τFun r) = r := fun r ↦
        Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ τFun (τFun r) = r)
          (fun i ↦ by simp [τFun]) (fun k ↦ by simp [τFun]) r
      let τ : Equiv.Perm (Fin 6) :=
        { toFun := τFun, invFun := τFun, left_inv := hτ_inv, right_inv := hτ_inv }
      refine ⟨τ, fun r ↦ Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ τ r ≠ r)
        (fun i h ↦ by have hv := congrArg Fin.val h; simp [τ, τFun] at hv; omega)
        (fun k h ↦ by have hv := congrArg Fin.val h; simp [τ, τFun] at hv; omega) r, hτ_inv,
        fun r ↦ Fin.addCases (m := 3) (n := 3)
          (motive := fun r ↦ signedSixTuple x r + signedSixTuple x (τ r) = 0) ?_ ?_ r⟩
      · intro i; have hi := hσ i; simp only [firstThree_apply, lastThree_apply] at hi
        have hτc : τ (Fin.castAdd 3 i) = (σ i).addNat 3 := by simp [τ, τFun]
        rw [hτc, signedSixTuple_castAdd, signedSixTuple_addNat, hi, add_neg_cancel]
      · intro k; have hk := hσ (σ.symm k)
        simp only [firstThree_apply, lastThree_apply, Equiv.apply_symm_apply] at hk
        simp only [Fin.natAdd_eq_addNat]
        have hτn : τ (k.addNat 3) = Fin.castAdd 3 (σ.symm k) := by simp [τ, τFun]
        rw [hτn, signedSixTuple_addNat, signedSixTuple_castAdd, hk, neg_add_cancel]
    · let ρ : Equiv.Perm (Fin 6) :=
        { toFun := appendThree (fun i ↦ Fin.castAdd 3 (σ₁ i)) (fun k ↦ (σ₂ k).addNat 3)
          invFun := appendThree (fun i ↦ Fin.castAdd 3 (σ₁.symm i)) (fun k ↦ (σ₂.symm k).addNat 3)
          left_inv := fun r ↦
            Fin.addCases (m := 3) (n := 3) (fun i ↦ by simp) (fun k ↦ by simp) r
          right_inv := fun r ↦
            Fin.addCases (m := 3) (n := 3) (fun i ↦ by simp) (fun k ↦ by simp) r }
      have hρ_cast : ∀ i : Fin 3, ρ (Fin.castAdd 3 i) = Fin.castAdd 3 (σ₁ i) := fun i ↦ by simp [ρ]
      have hρ_add : ∀ k : Fin 3, ρ (k.addNat 3) = (σ₂ k).addNat 3 := fun k ↦ by simp [ρ]
      let τBase : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 3 4 * Equiv.swap 2 5
      have hbase_fp : ∀ s : Fin 6, τBase s ≠ s := by decide
      have hbase_inv : ∀ s : Fin 6, τBase (τBase s) = s := by decide
      let τ : Equiv.Perm (Fin 6) := ρ.symm.trans (τBase.trans ρ)
      refine ⟨τ, fun r h ↦ hbase_fp (ρ.symm r) (ρ.injective (by simpa [τ] using h)),
        fun r ↦ by simp [τ, hbase_inv], fun r ↦ ?_⟩
      obtain ⟨s, rfl⟩ := ρ.surjective r
      rw [show τ (ρ s) = ρ (τBase s) by simp [τ]]
      simp only [firstThree_apply, lastThree_apply] at hy01 hz01 hyz2
      have hc0 : ρ 0 = Fin.castAdd 3 (σ₁ 0) := hρ_cast 0
      have hc1 : ρ 1 = Fin.castAdd 3 (σ₁ 1) := hρ_cast 1
      have hc2 : ρ 2 = Fin.castAdd 3 (σ₁ 2) := hρ_cast 2
      have hn0 : ρ 3 = (σ₂ 0).addNat 3 := hρ_add 0; have hn1 : ρ 4 = (σ₂ 1).addNat 3 := hρ_add 1
      have hn2 : ρ 5 = (σ₂ 2).addNat 3 := hρ_add 2
      fin_cases s
      · change signedSixTuple x (ρ 0) + signedSixTuple x (ρ 1) = 0; simpa [hc0, hc1] using hy01
      · change signedSixTuple x (ρ 1) + signedSixTuple x (ρ 0) = 0
        rw [add_comm]; simpa [hc0, hc1] using hy01
      · change signedSixTuple x (ρ 2) + signedSixTuple x (ρ 5) = 0; simp [hc2, hn2, hyz2]
      · change signedSixTuple x (ρ 3) + signedSixTuple x (ρ 4) = 0
        simp only [hn0, hn1, signedSixTuple_addNat, ← neg_add, hz01, neg_zero]
      · change signedSixTuple x (ρ 4) + signedSixTuple x (ρ 3) = 0
        rw [add_comm]; simp only [hn0, hn1, signedSixTuple_addNat, ← neg_add, hz01, neg_zero]
      · change signedSixTuple x (ρ 5) + signedSixTuple x (ρ 2) = 0; simp [hc2, hn2, hyz2]

/-- When no two distinct entries of `firstThree x` sum to zero, `IsSignedPermPaired x` reduces to
permutation equivalence between `firstThree x` and `lastThree x`. -/
theorem isSignedPermPaired_iff_exists_perm_of_pair_sum_ne_zero {R : Type*} [AddCommGroup R]
    {x : Fin 6 → R} (hpair : ∀ i j : Fin 3, i ≠ j → firstThree x i + firstThree x j ≠ 0) :
    IsSignedPermPaired x ↔ ∃ σ : Equiv.Perm (Fin 3), ∀ i, firstThree x i = lastThree x (σ i) := by
  rw [isSignedPermPaired_iff_perm_or_pairZero]
  exact ⟨fun h ↦ h.resolve_right fun ⟨σ₁, _, hy01, _, _⟩ ↦
    hpair (σ₁ 0) (σ₁ 1) (σ₁.injective.ne (by decide)) hy01, Or.inl⟩

/-- Concrete witness: the diagonal tuple $(1, 2, 3, 1, 2, 3)$ is special. -/
theorem isSixCubesSpecial_diag : IsSixCubesSpecial ![1, 2, 3, 1, 2, 3] := by
  rw [isSixCubesSpecial_iff_isSignedPermPaired, isSignedPermPaired_iff_perm_or_pairZero]
  exact Or.inl ⟨1, fun i ↦ by fin_cases i <;> rfl⟩

/-- Concrete non-special witness: the Hardy--Ramanujan taxicab tuple $(1, 12, 4, 9, 10, 4)$ lies on
the cubic fourfold ($1^3 + 12^3 + 4^3 = 9^3 + 10^3 + 4^3 = 1793$) yet is not special. -/
theorem not_isSixCubesSpecial_taxicab :
    sixCubesForm (![1, 12, 4, 9, 10, 4] : Fin 6 → ℤ) = 0 ∧
      ¬ IsSixCubesSpecial ![1, 12, 4, 9, 10, 4] := by
  refine ⟨by decide, ?_⟩
  rw [isSixCubesSpecial_iff_isSignedPermPaired,
    isSignedPermPaired_iff_exists_perm_of_pair_sum_ne_zero]
  · rintro ⟨σ, hσ⟩; have h0 := hσ 0; revert h0; generalize σ 0 = k; fin_cases k <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

end SpecialSubspaces

/-! ### 3. Smooth Weight Norms, Support Bounds, and Clean Weights -/

section SmoothWeights

/-- First-order partial derivative $\partial_{u_i} f(u)$ along coordinate $i \in \mathrm{Fin}\,s$.
-/
noncomputable def partialDerivCoord {s : ℕ} (i : Fin s) (f : (Fin s → ℝ) → ℝ)
    (u : Fin s → ℝ) : ℝ := deriv (fun t : ℝ ↦ f (Function.update u i t)) (u i)

theorem partialDerivCoord_def {s : ℕ} (i : Fin s) (f : (Fin s → ℝ) → ℝ) :
    partialDerivCoord i f = fun u ↦ deriv (fun t : ℝ ↦ f (Function.update u i t)) (u i) := by rfl

theorem partialDerivCoord_apply {s : ℕ} (i : Fin s) (f : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) :
    partialDerivCoord i f u = deriv (fun t : ℝ ↦ f (Function.update u i t)) (u i) := by rfl

/-- $m$-fold iterated coordinate partial derivative $\partial_{u_i}^m f$. -/
noncomputable def iteratedPartialDeriv {s : ℕ} (i : Fin s) (m : ℕ) (f : (Fin s → ℝ) → ℝ) :
    (Fin s → ℝ) → ℝ := (partialDerivCoord i)^[m] f

theorem iteratedPartialDeriv_def {s : ℕ} (i : Fin s) (m : ℕ) (f : (Fin s → ℝ) → ℝ) :
    iteratedPartialDeriv i m f = (partialDerivCoord i)^[m] f := by rfl

@[simp, grind =] theorem iteratedPartialDeriv_zero {s : ℕ} (i : Fin s) (f : (Fin s → ℝ) → ℝ) :
    iteratedPartialDeriv i 0 f = f := by rfl

theorem iteratedPartialDeriv_succ {s : ℕ} (i : Fin s) (m : ℕ) (f : (Fin s → ℝ) → ℝ) :
    iteratedPartialDeriv i (m + 1) f = partialDerivCoord i (iteratedPartialDeriv i m f) :=
  Function.iterate_succ_apply' (partialDerivCoord i) m f

/-- Multi-index partial derivative
$\partial_{u_0}^{\alpha_0} \cdots \partial_{u_{s-1}}^{\alpha_{s-1}} f$. -/
noncomputable def multiPartialDeriv {s : ℕ} (α : Fin s → ℕ) (f : (Fin s → ℝ) → ℝ) :
    (Fin s → ℝ) → ℝ :=
  (List.ofFn (id : Fin s → Fin s)).foldr (fun i g ↦ iteratedPartialDeriv i (α i) g) f

theorem multiPartialDeriv_def {s : ℕ} (α : Fin s → ℕ) (f : (Fin s → ℝ) → ℝ) :
    multiPartialDeriv α f =
      (List.ofFn (id : Fin s → Fin s)).foldr (fun i g ↦ iteratedPartialDeriv i (α i) g) f := by rfl

@[simp, grind =] theorem multiPartialDeriv_zero {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    multiPartialDeriv (0 : Fin s → ℕ) f = f := by
  rw [multiPartialDeriv_def]
  induction (List.ofFn (id : Fin s → Fin s)) with
  | nil => rfl
  | cons _ _ _ => simp

/-- Finset of multi-indices $\alpha : \mathrm{Fin}\,s \to \mathbb{N}$ of total degree
$\sum_i \alpha_i \le k$. -/
def multiIndicesLe (s k : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.range (k + 1)).filter fun α ↦ ∑ i, α i ≤ k

theorem multiIndicesLe_def (s k : ℕ) : multiIndicesLe s k =
    (Fintype.piFinset fun _ : Fin s ↦ Finset.range (k + 1)).filter fun α ↦ ∑ i, α i ≤ k := by rfl

@[simp, grind =] theorem mem_multiIndicesLe_iff {s k : ℕ} {α : Fin s → ℕ} :
    α ∈ multiIndicesLe s k ↔ ∑ i, α i ≤ k := by
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun hsum i ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum

theorem zero_mem_multiIndicesLe (s k : ℕ) : (0 : Fin s → ℕ) ∈ multiIndicesLe s k := by simp

/-- The $C^k$ supremum Sobolev norm
$\|f\|_{k, \infty} = \max_{|\alpha| \le k} \sup_{u \in \mathbb{R}^s} |\partial^\alpha f(u)|$. -/
noncomputable def sobolevSupNorm {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (multiIndicesLe s k).sup' ⟨0, zero_mem_multiIndicesLe s k⟩
    fun α ↦ sSup (Set.range fun u ↦ |multiPartialDeriv α f u|)

theorem sobolevSupNorm_def {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) : sobolevSupNorm k f =
    (multiIndicesLe s k).sup' ⟨0, zero_mem_multiIndicesLe s k⟩
      fun α ↦ sSup (Set.range fun u ↦ |multiPartialDeriv α f u|) := by rfl

/-- Nonnegativity $0 \le \|f\|_{k, \infty}$ for all $k$ and $f$. -/
theorem sobolevSupNorm_nonneg {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) :
    0 ≤ sobolevSupNorm k f := by
  rw [sobolevSupNorm_def]
  exact (Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact abs_nonneg _)).trans
    (Finset.le_sup' (f := fun α ↦ sSup (Set.range fun u ↦ |multiPartialDeriv α f u|))
      (zero_mem_multiIndicesLe s k))

/-- At $k = 0$, $\|f\|_{0, \infty} = \sup_u |f(u)|$. -/
theorem sobolevSupNorm_zero {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    sobolevSupNorm 0 f = sSup (Set.range fun u ↦ |f u|) := by
  have heq : multiIndicesLe s 0 = {0} := by
    ext α; simp only [mem_multiIndicesLe_iff, Finset.mem_singleton, Nat.le_zero,
      Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]; exact funext_iff.symm
  simp [sobolevSupNorm_def, heq]

/-- Monotonicity $\|f\|_{k_1, \infty} \le \|f\|_{k_2, \infty}$ for $k_1 \le k_2$. -/
theorem sobolevSupNorm_mono {s k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f : (Fin s → ℝ) → ℝ) :
    sobolevSupNorm k₁ f ≤ sobolevSupNorm k₂ f := by
  rw [sobolevSupNorm_def, sobolevSupNorm_def]
  exact Finset.sup'_le _ _ fun α hα ↦ Finset.le_sup'
    (f := fun β ↦ sSup (Set.range fun u ↦ |multiPartialDeriv β f u|))
    (mem_multiIndicesLe_iff.mpr ((mem_multiIndicesLe_iff.mp hα).trans hk))

private lemma tsupport_partialDerivCoord_subset {s : ℕ} (i : Fin s) (f : (Fin s → ℝ) → ℝ) :
    tsupport (partialDerivCoord i f) ⊆ tsupport f := by
  refine closure_minimal (fun u hu ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  have hev : f =ᶠ[𝓝 u] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hcont : Continuous (fun t : ℝ ↦ Function.update u i t) := by
    classical exact continuous_const.update i continuous_id
  have hmap : Tendsto (fun t : ℝ ↦ Function.update u i t) (𝓝 (u i)) (𝓝 u) := by
    classical simpa [Function.update_self] using hcont.tendsto (u i)
  have hev_t : (fun t : ℝ ↦ f (Function.update u i t)) =ᶠ[𝓝 (u i)] 0 := hmap.eventually hev
  exact hu (by rw [partialDerivCoord_apply, hev_t.deriv_eq]; simp)

private lemma hasCompactSupport_multiPartialDeriv {s : ℕ} (α : Fin s → ℕ) {f : (Fin s → ℝ) → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (multiPartialDeriv α f) := by
  have hstep : ∀ (j : Fin s) (m : ℕ) {g : (Fin s → ℝ) → ℝ},
      HasCompactSupport g → HasCompactSupport (iteratedPartialDeriv j m g) := fun j m ↦ by
    induction m with
    | zero => exact id
    | succ m ih =>
      intro g hg; rw [iteratedPartialDeriv_succ]
      exact HasCompactSupport.of_support_subset_isCompact (ih hg)
        (subset_tsupport _ |>.trans (tsupport_partialDerivCoord_subset j _))
  rw [multiPartialDeriv_def]
  induction (List.ofFn (id : Fin s → Fin s)) with
  | nil => exact hf
  | cons i _ ih => exact hstep i (α i) ih

private lemma bddAbove_range_abs_of_continuous_hasCompactSupport {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hcont : Continuous g) (hsupp : HasCompactSupport g) :
    BddAbove (Set.range fun u ↦ |g u|) := by
  obtain ⟨M, hM⟩ := (hsupp.image hcont.norm).bddAbove
  refine ⟨max M 0, ?_⟩; rintro _ ⟨u, rfl⟩
  by_cases hu : u ∈ tsupport g
  · exact (hM ⟨u, hu, rfl⟩).trans (le_max_left M 0)
  · simp [image_eq_zero_of_notMem_tsupport hu]

private lemma partialDerivCoord_eq_fderiv {s : ℕ} (i : Fin s) {f : (Fin s → ℝ) → ℝ}
    {u : Fin s → ℝ} (hf : DifferentiableAt ℝ f u) :
    partialDerivCoord i f u = fderiv ℝ f u (Pi.single i 1) := by
  classical
  have hupd : ∀ t : ℝ, Function.update u i t = u + (t - u i) • Pi.single i (1 : ℝ) := fun t ↦ by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  have hlin : HasDerivAt (fun t : ℝ ↦ u + (t - u i) • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) (u i) := by
    simpa using ((hasDerivAt_id (u i)).sub_const (u i)).smul_const (Pi.single i (1 : ℝ))
      |>.const_add u
  have hu0 : u + (u i - u i) • Pi.single i (1 : ℝ) = u := by simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Function.update u i t))
      (fderiv ℝ f u (Pi.single i 1)) (u i) := by
    simp_rw [hupd]; exact HasFDerivAt.comp_hasDerivAt (u i) (hu0.symm ▸ hf.hasFDerivAt) hlin
  rw [partialDerivCoord_apply, hcomp.deriv]

private lemma partialDerivCoord_comp_euclideanEquiv {s : ℕ} (i : Fin s) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    (partialDerivCoord i f) ∘ (EuclideanSpace.equiv (Fin s) ℝ) =
      TauCeti.coordinateDeriv [i] (f ∘ (EuclideanSpace.equiv (Fin s) ℝ)) := by
  classical
  set L := EuclideanSpace.equiv (Fin s) ℝ; ext x
  have hdiff : DifferentiableAt ℝ f (L x) := (hf.differentiable (by simp)).differentiableAt
  rw [Function.comp_apply, partialDerivCoord_eq_fderiv i hdiff, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil, (hdiff.hasFDerivAt.comp x L.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsingle : L (EuclideanSpace.single i 1) = Pi.single i 1 := by
    ext j; simp [L, PiLp.single_apply, Pi.single_apply]
  rw [hsingle]

private def multiIndexWord {s : ℕ} (α : Fin s → ℕ) : List (Fin s) :=
  (List.ofFn (id : Fin s → Fin s)).flatMap fun i ↦ List.replicate (α i) i

private lemma multiPartialDeriv_comp_euclideanEquiv {s : ℕ} (α : Fin s → ℕ)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    (multiPartialDeriv α f) ∘ (EuclideanSpace.equiv (Fin s) ℝ) =
      TauCeti.coordinateDeriv (multiIndexWord α) (f ∘ (EuclideanSpace.equiv (Fin s) ℝ)) := by
  set L := EuclideanSpace.equiv (Fin s) ℝ
  have hcontL : ∀ g : (Fin s → ℝ) → ℝ, ContDiff ℝ ∞ (g ∘ L) ↔ ContDiff ℝ ∞ g := fun g ↦
    ⟨fun hg ↦ by simpa [Function.comp_def] using hg.comp L.symm.contDiff,
      fun hg ↦ hg.comp L.contDiff⟩
  have hiter : ∀ (i : Fin s) (m : ℕ) {g : (Fin s → ℝ) → ℝ}, ContDiff ℝ ∞ g →
      (iteratedPartialDeriv i m g) ∘ L = TauCeti.coordinateDeriv (List.replicate m i) (g ∘ L) ∧
        ContDiff ℝ ∞ (iteratedPartialDeriv i m g) := fun i m ↦ by
    induction m with
    | zero => exact fun hg ↦ ⟨by simp [TauCeti.coordinateDeriv_nil], hg⟩
    | succ m ih =>
      intro g hg; obtain ⟨ih_eq, ih_cd⟩ := ih hg
      have hstep : (partialDerivCoord i (iteratedPartialDeriv i m g)) ∘ L =
          TauCeti.coordinateDeriv (List.replicate (m + 1) i) (g ∘ L) := by
        rw [partialDerivCoord_comp_euclideanEquiv i ih_cd, ih_eq, ← TauCeti.coordinateDeriv_append]
        rfl
      have hcd' : ContDiff ℝ ∞ (iteratedPartialDeriv i (m + 1) g) := by
        rw [iteratedPartialDeriv_succ]
        exact (hcontL _).mp (hstep ▸ ((hcontL g).mpr hg).coordinateDeriv _)
      exact ⟨by rwa [iteratedPartialDeriv_succ], hcd'⟩
  rw [multiPartialDeriv_def, multiIndexWord]
  suffices ∀ l : List (Fin s),
      (l.foldr (fun i g ↦ iteratedPartialDeriv i (α i) g) f) ∘ L =
        TauCeti.coordinateDeriv (l.flatMap fun i ↦ List.replicate (α i) i) (f ∘ L) ∧
      ContDiff ℝ ∞ (l.foldr (fun i g ↦ iteratedPartialDeriv i (α i) g) f) from
    (this (List.ofFn (id : Fin s → Fin s))).1
  intro l; induction l with
  | nil => exact ⟨by rw [List.foldr_nil, List.flatMap_nil, TauCeti.coordinateDeriv_nil], hf⟩
  | cons i l ih =>
    obtain ⟨ih_eq, ih_cd⟩ := ih; obtain ⟨hi_eq, hi_cd⟩ := hiter i (α i) ih_cd
    refine ⟨?_, hi_cd⟩
    simp only [List.foldr_cons, List.flatMap_cons, TauCeti.coordinateDeriv_append]
    rw [hi_eq, ih_eq]

private lemma contDiff_multiPartialDeriv {s : ℕ} (α : Fin s → ℕ) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (multiPartialDeriv α f) := by
  set L := EuclideanSpace.equiv (Fin s) ℝ
  have hcomp : ((multiPartialDeriv α f) ∘ L) ∘ L.symm = multiPartialDeriv α f := by ext u; simp
  rw [← hcomp, multiPartialDeriv_comp_euclideanEquiv α hf]
  exact ((hf.comp L.contDiff).coordinateDeriv (multiIndexWord α)).comp L.symm.contDiff

/-- Pointwise bound $|f(u)| \le \|f\|_{0, \infty}$ for continuous compactly supported $f$. -/
theorem abs_apply_le_sobolevSupNorm_zero {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (u : Fin s → ℝ) :
    |f u| ≤ sobolevSupNorm 0 f := by
  rw [sobolevSupNorm_zero]
  exact le_csSup (bddAbove_range_abs_of_continuous_hasCompactSupport hf_cont hf_supp) ⟨u, rfl⟩

/-- Pointwise bound $|\partial^\alpha f(u)| \le \|f\|_{k, \infty}$ whenever $\sum_i \alpha_i \le k$
and $f \in C^\infty_c(\mathbb{R}^s)$. -/
theorem abs_multiPartialDeriv_le_sobolevSupNorm {s k : ℕ} {α : Fin s → ℕ}
    (hα : ∑ i, α i ≤ k) {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (u : Fin s → ℝ) :
    |multiPartialDeriv α f u| ≤ sobolevSupNorm k f := by
  rw [sobolevSupNorm_def]
  exact (le_csSup (bddAbove_range_abs_of_continuous_hasCompactSupport
      (contDiff_multiPartialDeriv α hf).continuous (hasCompactSupport_multiPartialDeriv α hsupp))
      ⟨u, rfl⟩).trans
    (Finset.le_sup' (f := fun β ↦ sSup (Set.range fun v ↦ |multiPartialDeriv β f v|))
      (mem_multiIndicesLe_iff.mpr hα))

private lemma coordinateDeriv_perm {s : ℕ} {w₁ w₂ : List (Fin s)} (hp : w₁.Perm w₂)
    {g : TauCeti.CoordinateSpace s → ℝ} (hg : ContDiff ℝ ∞ g) :
    TauCeti.coordinateDeriv w₁ g = TauCeti.coordinateDeriv w₂ g := by
  induction hp with
  | nil => rfl
  | cons j _ ih => ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, ih]
  | swap j l w =>
    ext x
    change TauCeti.coordinateDeriv ([l, j] ++ w) g x = TauCeti.coordinateDeriv ([j, l] ++ w) g x
    rw [TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_append]
    exact TauCeti.coordinateDeriv_pair_comm ((hg.coordinateDeriv w).of_le (by simp)) l j x
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma count_multiIndexWord {s : ℕ} (α : Fin s → ℕ) (j : Fin s) :
    (multiIndexWord α).count j = α j := by
  have hcount_rep : ∀ (l : List (Fin s)), l.Nodup →
      (l.flatMap fun i ↦ List.replicate (α i) i).count j = if j ∈ l then α j else 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hin, hnodup⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, List.count_append, ih hnodup, List.count_replicate]
      by_cases hij : i = j
      · subst hij; simp [hin]
      · simp [hij, Ne.symm hij]
  have hnodup : (List.ofFn (id : Fin s → Fin s)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hmem : j ∈ List.ofFn (id : Fin s → Fin s) := List.mem_ofFn.mpr ⟨j, rfl⟩
  rw [multiIndexWord, hcount_rep _ hnodup, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]

private lemma sum_count_list {s : ℕ} (w : List (Fin s)) :
    ∑ i : Fin s, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hcons : ∀ i : Fin s, (a :: w).count i = w.count i + if i = a then 1 else 0 := fun i ↦ by
      by_cases hia : i = a
      · subst hia; simp [List.count_cons_self]
      · simp [List.count_cons_of_ne (Ne.symm hia), hia]
    simp_rw [hcons]; rw [Finset.sum_add_distrib, ih]; simp

private lemma abs_coordinateDeriv_comp_euclideanEquiv_le_sobolevSupNorm {s k : ℕ}
    (w : List (Fin s)) (hw : w.length ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (x : TauCeti.CoordinateSpace s) :
    |TauCeti.coordinateDeriv w (f ∘ (EuclideanSpace.equiv (Fin s) ℝ)) x| ≤ sobolevSupNorm k f := by
  set L := EuclideanSpace.equiv (Fin s) ℝ; set α : Fin s → ℕ := fun i ↦ w.count i
  have hperm : w.Perm (multiIndexWord α) :=
    List.perm_iff_count.mpr fun j ↦ (count_multiIndexWord α j).symm
  have hval : TauCeti.coordinateDeriv (multiIndexWord α) (f ∘ L) x = multiPartialDeriv α f (L x) :=
    congr_fun (multiPartialDeriv_comp_euclideanEquiv α hf).symm x
  rw [coordinateDeriv_perm hperm (hf.comp L.contDiff), hval]
  exact abs_multiPartialDeriv_le_sobolevSupNorm (by simpa [α, sum_count_list] using hw) hf hsupp _

/-- Iterated Fréchet derivative bound on Euclidean space: for $f \in C^\infty_c(\mathbb{R}^s)$ and
$p \le k$, $\|D^p (f \circ \mathrm{equiv})(x)\| \le s^p \|f\|_{k, \infty}$. -/
theorem norm_iteratedFDeriv_comp_euclideanEquiv_le_sobolevSupNorm {s p k : ℕ} (hpk : p ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (x : TauCeti.CoordinateSpace s) :
    ‖iteratedFDeriv ℝ p (f ∘ (EuclideanSpace.equiv (Fin s) ℝ)) x‖ ≤
      (s : ℝ) ^ p * sobolevSupNorm k f := by
  set L := EuclideanSpace.equiv (Fin s) ℝ
  have hcd : ContDiff ℝ p (f ∘ L) := (hf.comp L.contDiff).of_le (by simp)
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hcd x).trans ?_
  calc ∑ r : Fin p → Fin s, ‖TauCeti.coordinateDeriv (List.ofFn r) (f ∘ L) x‖
      ≤ ∑ _r : Fin p → Fin s, sobolevSupNorm k f := Finset.sum_le_sum fun r _ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_coordinateDeriv_comp_euclideanEquiv_le_sobolevSupNorm (List.ofFn r)
          (by simpa using hpk) hf hsupp x
    _ = (s : ℝ) ^ p * sobolevSupNorm k f := by simp [Finset.sum_const, Fintype.card_fin]

/-- Iterated Fréchet derivative bound on $(\mathrm{Fin}\,s \to \mathbb{R})$ (equipped with the
supremum norm): for $f \in C^\infty_c(\mathbb{R}^s)$ and $p \le k$,
$\|D^p f(u)\| \le s^p \|f\|_{k, \infty}$. -/
theorem norm_iteratedFDeriv_le_sobolevSupNorm {s p k : ℕ} (hpk : p ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (u : Fin s → ℝ) :
    ‖iteratedFDeriv ℝ p f u‖ ≤ (s : ℝ) ^ p * sobolevSupNorm k f := by
  classical
  set L := EuclideanSpace.equiv (Fin s) ℝ; set M := iteratedFDeriv ℝ p f u
  have hnonneg : 0 ≤ (s : ℝ) ^ p * sobolevSupNorm k f :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg s) p) (sobolevSupNorm_nonneg k f)
  refine M.opNorm_le_bound hnonneg fun v ↦ ?_
  have hv : v = fun m : Fin p ↦ ∑ j : Fin s, v m j • Pi.single j (1 : ℝ) := by
    ext m j; simp [Pi.single_apply]
  have hM_single : ∀ r : Fin p → Fin s, ‖M (fun m ↦ Pi.single (r m) 1)‖ ≤ sobolevSupNorm k f :=
    fun r ↦ by
      have hcdE : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
      have hcomp : iteratedFDeriv ℝ p ((f ∘ L) ∘ L.symm) u =
          (iteratedFDeriv ℝ p (f ∘ L) (L.symm u)).compContinuousLinearMap fun _ ↦
            L.symm.toContinuousLinearMap :=
        L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right hcdE u (by simp)
      have happly : M (fun m ↦ Pi.single (r m) 1) =
          iteratedFDeriv ℝ p (f ∘ L) (L.symm u) (fun m ↦ L.symm (Pi.single (r m) 1)) := by
        have hf_eq' : f = (f ∘ L) ∘ L.symm := by ext y; simp
        change iteratedFDeriv ℝ p f u _ = _; rw [hf_eq', hcomp]; rfl
      have hLsymm : ∀ j : Fin s, L.symm (Pi.single j 1) = EuclideanSpace.single j 1 := fun j ↦ by
        apply L.injective; ext l; simp [L, PiLp.single_apply]
      simp_rw [hLsymm] at happly
      rw [← TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv r (hcdE.of_le (by simp)) (L.symm u)]
        at happly
      rw [happly, Real.norm_eq_abs]
      exact abs_coordinateDeriv_comp_euclideanEquiv_le_sobolevSupNorm (List.ofFn r)
        (by simpa using hpk) hf hsupp (L.symm u)
  conv_lhs => rw [hv]
  rw [M.map_sum]; refine (norm_sum_le _ _).trans ?_
  calc ∑ r : Fin p → Fin s, ‖M fun m ↦ v m (r m) • Pi.single (r m) 1‖
      ≤ ∑ _r : Fin p → Fin s, sobolevSupNorm k f * ∏ m : Fin p, ‖v m‖ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
        refine mul_le_mul (hM_single r) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (sobolevSupNorm_nonneg k f)
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (v m) (r m)
    _ = (s : ℝ) ^ p * sobolevSupNorm k f * ∏ m : Fin p, ‖v m‖ := by
        simp [Finset.sum_const, Fintype.card_fin, mul_assoc]

/-- Predicate that a positive integer $B \ge 1$ bounds the support of $f$ inside the $\ell^\infty$
annulus $B^{-1} \le \|u\| \le B$. -/
def IsAnnularSupportBound {s : ℕ} (f : (Fin s → ℝ) → ℝ) (B : ℕ) : Prop :=
  1 ≤ B ∧ ∀ u ∈ tsupport f, (B : ℝ)⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ (B : ℝ)

theorem isAnnularSupportBound_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) (B : ℕ) :
    IsAnnularSupportBound f B =
      (1 ≤ B ∧ ∀ u ∈ tsupport f, (B : ℝ)⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ (B : ℝ)) := by rfl

@[simp, grind =] theorem isAnnularSupportBound_iff {s : ℕ} {f : (Fin s → ℝ) → ℝ} {B : ℕ} :
    IsAnnularSupportBound f B ↔
      1 ≤ B ∧ ∀ u ∈ tsupport f, (B : ℝ)⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ (B : ℝ) := by rfl

/-- Minimal integer $B(f) \ge 1$ such that $B(f)^{-1} \le \|u\| \le B(f)$ for all
$u \in \mathrm{Supp}(f)$, defaulting to $1$ when no such bound exists. -/
noncomputable def annularSupportBound {s : ℕ} (f : (Fin s → ℝ) → ℝ) : ℕ :=
  @dite ℕ (∃ B : ℕ, IsAnnularSupportBound f B) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (IsAnnularSupportBound f) (Classical.decPred _) h) (fun _ ↦ 1)

theorem annularSupportBound_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) : annularSupportBound f =
    @dite ℕ (∃ B : ℕ, IsAnnularSupportBound f B) (Classical.propDecidable _)
      (fun h ↦ @Nat.find (IsAnnularSupportBound f) (Classical.decPred _) h) (fun _ ↦ 1) := by rfl

/-- Unconditional positivity $1 \le B(f)$. -/
theorem one_le_annularSupportBound {s : ℕ} (f : (Fin s → ℝ) → ℝ) : 1 ≤ annularSupportBound f := by
  classical
  rw [annularSupportBound_def]; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Minimality of $B(f)$ among all annular support bounds $B$. -/
theorem annularSupportBound_le_of_isAnnularSupportBound {s : ℕ} {f : (Fin s → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound f B) : annularSupportBound f ≤ B := by
  classical
  have hex : ∃ B : ℕ, IsAnnularSupportBound f B := ⟨B, hB⟩
  simp only [annularSupportBound_def, hex, ↓reduceDIte]; exact Nat.find_min' hex hB

/-- Every compactly supported function $f$ with $0 \notin \mathrm{Supp}(f)$ satisfies
`IsAnnularSupportBound f (annularSupportBound f)`. -/
theorem isAnnularSupportBound_annularSupportBound {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hsupp : HasCompactSupport f) (h0 : (0 : Fin s → ℝ) ∉ tsupport f) :
    IsAnnularSupportBound f (annularSupportBound f) := by
  classical
  have hex : ∃ B : ℕ, IsAnnularSupportBound f B := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨u₁, _, hmax⟩ := hsupp.exists_isMaxOn hne continuous_norm.continuousOn
      obtain ⟨u₀, hu₀, hmin⟩ := hsupp.exists_isMinOn hne continuous_norm.continuousOn
      have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr fun h ↦ h0 (h ▸ hu₀)
      set B : ℕ := max 1 (Nat.ceil (max ‖u₁‖ ‖u₀‖⁻¹))
      refine ⟨B, le_max_left _ _, fun u hu ↦ ⟨?_, ?_⟩⟩
      · have hB_inv : ‖u₀‖⁻¹ ≤ (B : ℝ) := (le_max_right ‖u₁‖ ‖u₀‖⁻¹).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
        exact (inv_le_of_inv_le₀ hu₀_pos hB_inv).trans (hmin hu)
      · exact (hmax hu).trans ((le_max_left ‖u₁‖ ‖u₀‖⁻¹).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)))
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨1, le_rfl, by simp [hne]⟩
  simp only [annularSupportBound_def, hex, ↓reduceDIte]; exact Nat.find_spec hex

/-- A weight $f : (\mathrm{Fin}\,s \to \mathbb{R}) \to \mathbb{R}$ is *clean* if its topological
support avoids all coordinate hyperplanes $\{u \mid \prod_i u_i = 0\}$. -/
def IsCleanWeight {s : ℕ} (f : (Fin s → ℝ) → ℝ) : Prop :=
  Disjoint (tsupport f) {u : Fin s → ℝ | ∏ i, u i = 0}

theorem isCleanWeight_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    IsCleanWeight f = Disjoint (tsupport f) {u : Fin s → ℝ | ∏ i, u i = 0} := by rfl

@[simp, grind =] theorem isCleanWeight_iff {s : ℕ} {f : (Fin s → ℝ) → ℝ} :
    IsCleanWeight f ↔ Disjoint (tsupport f) {u : Fin s → ℝ | ∏ i, u i = 0} := by rfl

/-- Every clean weight in dimension $s \ge 1$ has $0 \notin \mathrm{Supp}(f)$. -/
theorem IsCleanWeight.zero_notMem_tsupport {s : ℕ} (hs : 1 ≤ s) {f : (Fin s → ℝ) → ℝ}
    (hf : IsCleanWeight f) : (0 : Fin s → ℝ) ∉ tsupport f := fun h0 ↦
  Set.disjoint_left.mp hf h0 (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hs⟩) rfl)

end SmoothWeights

/-! ### 4. Densities, Point Counts, Error Term, and Hardy--Littlewood--Hooley Conjectures -/

section DensitiesAndConjectures

/-- Archimedean local density $\sigma_{\infty, w} = \lim_{\varepsilon \to 0^+}
(2\varepsilon)^{-1} \int_{|F(x)| \le \varepsilon} w(x)\,dx$ of the six-cubes cubic fourfold. -/
noncomputable def sixCubesRealDensity (w : (Fin 6 → ℝ) → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ (2 * ε)⁻¹ * ∫ x in {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε}, w x

theorem sixCubesRealDensity_def (w : (Fin 6 → ℝ) → ℝ) : sixCubesRealDensity w =
    limUnder (𝓝[>] (0 : ℝ))
      fun ε ↦ (2 * ε)⁻¹ * ∫ x in {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε}, w x := by rfl

/-- $p$-adic local density $\sigma_p(d) = \lim_{l \to \infty} p^{-5l}
\#\{x \in (\mathbb{Z}/p^l\mathbb{Z})^6 : F(x) = 0 \text{ and } \gcd(p^l, d) \mid F_0(y), F_0(z)\}$,
where divisibility modulo $\gcd(p^l, d)$ is expressed via `ZMod.castHom`. -/
noncomputable def sixCubesPadicDensity (p d : ℕ) : ℝ :=
  limUnder atTop fun l : ℕ ↦ ((p : ℝ) ^ (5 * l))⁻¹ *
    (Nat.card {x : Fin 6 → ZMod (p ^ l) // sixCubesForm x = 0 ∧
      ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
        (sumThreeCubes (firstThree x)) = 0 ∧
      ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
        (sumThreeCubes (lastThree x)) = 0} : ℝ)

theorem sixCubesPadicDensity_def (p d : ℕ) : sixCubesPadicDensity p d =
    limUnder atTop fun l : ℕ ↦ ((p : ℝ) ^ (5 * l))⁻¹ *
      (Nat.card {x : Fin 6 → ZMod (p ^ l) // sixCubesForm x = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
          (sumThreeCubes (firstThree x)) = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
          (sumThreeCubes (lastThree x)) = 0} : ℝ) := by rfl

/-- For $p \ne 0$, `sixCubesPadicDensity p d` rewrites directly in terms of finite `Finset.filter`
cardinalities over `Fin 6 → ZMod (p ^ l)`. -/
theorem sixCubesPadicDensity_eq_limUnder_finset_card (p d : ℕ) [NeZero p] :
    sixCubesPadicDensity p d = limUnder atTop fun l : ℕ ↦ ((p : ℝ) ^ (5 * l))⁻¹ *
      ((Finset.univ.filter fun x : Fin 6 → ZMod (p ^ l) ↦ sixCubesForm x = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
          (sumThreeCubes (firstThree x)) = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
          (sumThreeCubes (lastThree x)) = 0).card : ℝ) := by
  classical
  rw [sixCubesPadicDensity_def]; congr 1; ext l; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Singular series $\mathfrak{S}(d) = \prod_{p\text{ prime}} \sigma_p(d)$ at level $d$. -/
noncomputable def sixCubesSingularSeries (d : ℕ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime}, sixCubesPadicDensity p.1 d

theorem sixCubesSingularSeries_def (d : ℕ) :
    sixCubesSingularSeries d = ∏' p : {p : ℕ // p.Prime}, sixCubesPadicDensity p.1 d := by rfl

/-- Weighted integral point count $N_w(X; d) = \sum_{x \in \mathbb{Z}^6,\, F(x) = 0,\,
d \mid F_0(y), F_0(z)} w(x / X)$. -/
noncomputable def sixCubesPointCount (w : (Fin 6 → ℝ) → ℝ) (X d : ℕ) : ℝ :=
  ∑' x : Fin 6 → ℤ, if sixCubesForm x = 0 ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
      (d : ℤ) ∣ sumThreeCubes (lastThree x) then w (fun i ↦ (x i : ℝ) / (X : ℝ)) else 0

theorem sixCubesPointCount_def (w : (Fin 6 → ℝ) → ℝ) (X d : ℕ) : sixCubesPointCount w X d =
    ∑' x : Fin 6 → ℤ, if sixCubesForm x = 0 ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
        (d : ℤ) ∣ sumThreeCubes (lastThree x) then w (fun i ↦ (x i : ℝ) / (X : ℝ)) else 0 := by rfl

/-- Weighted special point count $\sum_{\text{special } x \in \mathbb{Z}^6,\,
d \mid F_0(y), F_0(z)} w(x / X)$. -/
noncomputable def sixCubesSpecialCount (w : (Fin 6 → ℝ) → ℝ) (X d : ℕ) : ℝ :=
  ∑' x : Fin 6 → ℤ, @ite ℝ (IsSixCubesSpecial x ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
      (d : ℤ) ∣ sumThreeCubes (lastThree x))
    (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance)
    (w fun i ↦ (x i : ℝ) / (X : ℝ)) 0

theorem sixCubesSpecialCount_def (w : (Fin 6 → ℝ) → ℝ) (X d : ℕ) : sixCubesSpecialCount w X d =
    ∑' x : Fin 6 → ℤ, @ite ℝ (IsSixCubesSpecial x ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
        (d : ℤ) ∣ sumThreeCubes (lastThree x))
      (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance)
      (w fun i ↦ (x i : ℝ) / (X : ℝ)) 0 := by rfl

private lemma apply_div_eq_zero_of_notMem_pi_Icc {s : ℕ} {w : (Fin s → ℝ) → ℝ} {R : ℝ}
    (hsupp : ∀ u ∈ tsupport w, ‖u‖ ≤ R) {X : ℕ} (hX : 1 ≤ X) {M : ℤ}
    (hM : R * (X : ℝ) ≤ (M : ℝ)) {x : Fin s → ℤ}
    (hx : x ∉ Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-M) M) :
    w (fun i ↦ (x i : ℝ) / (X : ℝ)) = 0 := by
  by_contra hne
  have hnorm := hsupp _ (subset_tsupport w (Function.mem_support.mpr hne))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  apply hx; rw [Fintype.mem_piFinset]; intro i
  have hi : |(x i : ℝ)| / (X : ℝ) ≤ R := by
    have := (norm_le_pi_norm (fun j ↦ (x j : ℝ) / (X : ℝ)) i).trans hnorm
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos hXpos] at this
  have hcast := abs_le.mp (((div_le_iff₀ hXpos).mp hi).trans hM)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hcast.1, by exact_mod_cast hcast.2⟩

/-- Finite-box reduction for `sixCubesPointCount` under `IsAnnularSupportBound w B` and
$1 \le X$. -/
theorem sixCubesPointCount_eq_sum_Icc_of_isAnnularSupportBound {w : (Fin 6 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound w B) {X : ℕ} (hX : 1 ≤ X) (d : ℕ) :
    sixCubesPointCount w X d =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Finset.Icc (-(B * X : ℤ)) (B * X : ℤ)),
        if sixCubesForm x = 0 ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
            (d : ℤ) ∣ sumThreeCubes (lastThree x) then w (fun i ↦ (x i : ℝ) / (X : ℝ)) else 0 := by
  rw [sixCubesPointCount_def]; refine tsum_eq_sum fun x hx ↦ ?_; split_ifs
  · exact apply_div_eq_zero_of_notMem_pi_Icc (fun u hu ↦ (hB.2 u hu).2) hX
      (by push_cast; exact le_rfl) hx
  · rfl

/-- Finite-box reduction for `sixCubesSpecialCount` under `IsAnnularSupportBound w B` and
$1 \le X$. -/
theorem sixCubesSpecialCount_eq_sum_Icc_of_isAnnularSupportBound {w : (Fin 6 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound w B) {X : ℕ} (hX : 1 ≤ X) (d : ℕ) :
    sixCubesSpecialCount w X d =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Finset.Icc (-(B * X : ℤ)) (B * X : ℤ)),
        @ite ℝ (IsSixCubesSpecial x ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
            (d : ℤ) ∣ sumThreeCubes (lastThree x))
          (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance)
          (w fun i ↦ (x i : ℝ) / (X : ℝ)) 0 := by
  classical
  rw [sixCubesSpecialCount_def]; refine tsum_eq_sum fun x hx ↦ ?_; split_ifs
  · exact apply_div_eq_zero_of_notMem_pi_Icc (fun u hu ↦ (hB.2 u hu).2) hX
      (by push_cast; exact le_rfl) hx
  · rfl

private lemma exists_finset_tsum_ite_div_eq_sum (P : (Fin 6 → ℤ) → Prop) [DecidablePred P]
    {w : (Fin 6 → ℝ) → ℝ} (hw : HasCompactSupport w) {X : ℕ} (hX : 1 ≤ X) :
    ∃ M : ℤ, 0 ≤ M ∧
      (∑' x : Fin 6 → ℤ, if P x then w (fun i ↦ (x i : ℝ) / (X : ℝ)) else 0) =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Finset.Icc (-M) M),
          if P x then w (fun i ↦ (x i : ℝ) / (X : ℝ)) else 0 := by
  obtain ⟨R, hR⟩ := hw.isBounded.subset_closedBall (0 : Fin 6 → ℝ)
  set Rnat : ℕ := Nat.ceil (max R 0)
  have hsupp : ∀ u ∈ tsupport w, ‖u‖ ≤ (Rnat : ℝ) := fun u hu ↦
    (show ‖u‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu).trans
      ((le_max_left R 0).trans (Nat.le_ceil _))
  refine ⟨(Rnat * X : ℕ), Nat.cast_nonneg _, tsum_eq_sum fun x hx ↦ ?_⟩; split_ifs
  · exact apply_div_eq_zero_of_notMem_pi_Icc hsupp hX (by push_cast; exact le_rfl) hx
  · rfl

/-- For any compactly supported weight $w$ and $1 \le X$, `sixCubesPointCount w X d` reduces to a
finite box $[-M, M]^6$. -/
theorem exists_finset_sixCubesPointCount_eq_sum {w : (Fin 6 → ℝ) → ℝ} (hw : HasCompactSupport w)
    {X : ℕ} (hX : 1 ≤ X) (d : ℕ) : ∃ M : ℤ, 0 ≤ M ∧ sixCubesPointCount w X d =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Finset.Icc (-M) M),
        if sixCubesForm x = 0 ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
            (d : ℤ) ∣ sumThreeCubes (lastThree x) then w (fun i ↦ (x i : ℝ) / (X : ℝ)) else 0 := by
  rw [sixCubesPointCount_def]; exact exists_finset_tsum_ite_div_eq_sum _ hw hX

/-- For any compactly supported weight $w$ and $1 \le X$, `sixCubesSpecialCount w X d` reduces to a
finite box $[-M, M]^6$. -/
theorem exists_finset_sixCubesSpecialCount_eq_sum {w : (Fin 6 → ℝ) → ℝ} (hw : HasCompactSupport w)
    {X : ℕ} (hX : 1 ≤ X) (d : ℕ) : ∃ M : ℤ, 0 ≤ M ∧ sixCubesSpecialCount w X d =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 6 ↦ Finset.Icc (-M) M),
        @ite ℝ (IsSixCubesSpecial x ∧ (d : ℤ) ∣ sumThreeCubes (firstThree x) ∧
            (d : ℤ) ∣ sumThreeCubes (lastThree x))
          (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance)
          (w fun i ↦ (x i : ℝ) / (X : ℝ)) 0 := by
  classical
  rw [sixCubesSpecialCount_def]; exact exists_finset_tsum_ite_div_eq_sum _ hw hX

/-- Hardy--Littlewood--Hooley error term
$E_w(X; d) = N_w(X; d) - \mathfrak{S}(d) \sigma_{\infty, w} X^3 - N_{w, \mathrm{special}}(X; d)$. -/
noncomputable def sixCubesHLHError (w : (Fin 6 → ℝ) → ℝ) (X d : ℕ) : ℝ :=
  sixCubesPointCount w X d - sixCubesSingularSeries d * sixCubesRealDensity w * (X : ℝ) ^ 3 -
    sixCubesSpecialCount w X d

theorem sixCubesHLHError_def (w : (Fin 6 → ℝ) → ℝ) (X d : ℕ) : sixCubesHLHError w X d =
    sixCubesPointCount w X d - sixCubesSingularSeries d * sixCubesRealDensity w * (X : ℝ) ^ 3 -
      sixCubesSpecialCount w X d := by rfl

/-- Qualitative Hardy--Littlewood--Hooley--Manin conjecture at level $d$ for clean smooth compactly
supported weights on $\mathbb{R}^6$: $\lim_{X \to \infty} X^{-3} E_w(X; d) = 0$
(after Hooley, *J. Reine Angew. Math.* 369 (1986), 110--126, Conjecture 2;
Franke--Manin--Tschinkel, *Invent. Math.* 95 (1989), 421--435; Peyre, *Duke Math. J.* 79 (1995),
101--218; Vaughan--Wooley, *Duke Math. J.* 80 (1995), 669--716, Appendix; Diaconu (2019)). -/
def SixCubesSoftHLHConjecture (d : ℕ) : Prop :=
  ∀ w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → IsCleanWeight w →
    Tendsto (fun X : ℕ ↦ ((X : ℝ) ^ 3)⁻¹ * sixCubesHLHError w X d) atTop (𝓝 0)

theorem sixCubesSoftHLHConjecture_def (d : ℕ) : SixCubesSoftHLHConjecture d =
    (∀ w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → IsCleanWeight w →
      Tendsto (fun X : ℕ ↦ ((X : ℝ) ^ 3)⁻¹ * sixCubesHLHError w X d) atTop (𝓝 0)) := by rfl

@[simp, grind =] theorem sixCubesSoftHLHConjecture_iff {d : ℕ} : SixCubesSoftHLHConjecture d ↔
    ∀ w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → IsCleanWeight w →
      Tendsto (fun X : ℕ ↦ ((X : ℝ) ^ 3)⁻¹ * sixCubesHLHError w X d) atTop (𝓝 0) := by rfl

/-- Quantitative power-saving Hardy--Littlewood--Hooley conjecture with level exponent
$\xi \in \mathbb{N}$, saving $\delta \in \mathbb{R}$, and Sobolev order $k \in \mathbb{N}$: there
exists $C > 0$ such that $|E_w(X; d)| \le C \|w\|_{k, \infty} B(w)^k X^{3 - \delta}$ uniformly over
all clean $w \in C^\infty_c(\mathbb{R}^6)$ and integers $X \ge 1$, $1 \le d \le X^{\xi \delta}$
(after Hooley (1986), Conjecture 2; Heath-Brown, *Proc. London Math. Soc.* 77 (1998), 49--81;
Ghosh--Sarnak, *Comm. Pure Appl. Math.* 70 (2017), 689--747; Diaconu (2019)). -/
def SixCubesQuantitativeHLHConjecture (ξ : ℕ) (δ : ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → IsCleanWeight w →
    ∀ X d : ℕ, 1 ≤ X → 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ ((ξ : ℝ) * δ) → |sixCubesHLHError w X d| ≤
      C * sobolevSupNorm k w * (annularSupportBound w : ℝ) ^ k * (X : ℝ) ^ (3 - δ)

theorem sixCubesQuantitativeHLHConjecture_def (ξ : ℕ) (δ : ℝ) (k : ℕ) :
    SixCubesQuantitativeHLHConjecture ξ δ k =
      (∃ C : ℝ, 0 < C ∧ ∀ w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
        IsCleanWeight w → ∀ X d : ℕ, 1 ≤ X → 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ ((ξ : ℝ) * δ) →
          |sixCubesHLHError w X d| ≤
            C * sobolevSupNorm k w * (annularSupportBound w : ℝ) ^ k * (X : ℝ) ^ (3 - δ)) := by rfl

@[simp, grind =] theorem sixCubesQuantitativeHLHConjecture_iff {ξ : ℕ} {δ : ℝ} {k : ℕ} :
    SixCubesQuantitativeHLHConjecture ξ δ k ↔
      ∃ C : ℝ, 0 < C ∧ ∀ w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
        IsCleanWeight w → ∀ X d : ℕ, 1 ≤ X → 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ ((ξ : ℝ) * δ) →
          |sixCubesHLHError w X d| ≤
            C * sobolevSupNorm k w * (annularSupportBound w : ℝ) ^ k * (X : ℝ) ^ (3 - δ) := by rfl

/-- Parameter monotonicity of `SixCubesQuantitativeHLHConjecture`: decreasing $\delta$ and
increasing $k$ preserves the hypothesis. -/
theorem SixCubesQuantitativeHLHConjecture.mono {ξ : ℕ} {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ}
    (hδ : δ₂ ≤ δ₁) (hk : k₁ ≤ k₂) (h : SixCubesQuantitativeHLHConjecture ξ δ₁ k₁) :
    SixCubesQuantitativeHLHConjecture ξ δ₂ k₂ := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun w hw_cd hw_supp hw_clean X d hX hd hdX ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hdX' : (d : ℝ) ≤ (X : ℝ) ^ ((ξ : ℝ) * δ₁) :=
    hdX.trans (Real.rpow_le_rpow_of_exponent_le hX1
      (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg ξ)))
  refine (hbound w hw_cd hw_supp hw_clean X d hX hd hdX').trans ?_
  have hB1 : (1 : ℝ) ≤ (annularSupportBound w : ℝ) := by exact_mod_cast one_le_annularSupportBound w
  have hstep1 : C * sobolevSupNorm k₁ w ≤ C * sobolevSupNorm k₂ w :=
    mul_le_mul_of_nonneg_left (sobolevSupNorm_mono hk w) hC.le
  have hstep2 : C * sobolevSupNorm k₁ w * (annularSupportBound w : ℝ) ^ k₁ ≤
      C * sobolevSupNorm k₂ w * (annularSupportBound w : ℝ) ^ k₂ :=
    mul_le_mul hstep1 (pow_le_pow_right₀ hB1 hk) (by positivity)
      (mul_nonneg hC.le (sobolevSupNorm_nonneg k₂ w))
  exact mul_le_mul hstep2 (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)
    (mul_nonneg (mul_nonneg hC.le (sobolevSupNorm_nonneg k₂ w)) (by positivity))

/-- At level exponent $\xi = 0$, any positive power saving $\delta > 0$ implies the qualitative
conjecture `SixCubesSoftHLHConjecture 1`. -/
theorem SixCubesQuantitativeHLHConjecture.to_soft_one {δ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (h : SixCubesQuantitativeHLHConjecture 0 δ k) :
    SixCubesSoftHLHConjecture 1 := by
  obtain ⟨C, _, hbound⟩ := h
  intro w hw_cd hw_supp hw_clean
  set M : ℝ := C * sobolevSupNorm k w * (annularSupportBound w : ℝ) ^ k
  have htend : Tendsto (fun X : ℕ ↦ M * (X : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hb := hbound w hw_cd hw_supp hw_clean X 1 hX le_rfl (by simp)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hXpos 3))]
  calc ((X : ℝ) ^ 3)⁻¹ * |sixCubesHLHError w X 1|
      ≤ ((X : ℝ) ^ 3)⁻¹ * (M * (X : ℝ) ^ (3 - δ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M * (((X : ℝ) ^ (-3 : ℝ)) * (X : ℝ) ^ (3 - δ)) := by
        have hpow3 : ((X : ℝ) ^ 3)⁻¹ = (X : ℝ) ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast (X : ℝ) 3, ← Real.rpow_neg hXpos.le]; norm_num
        rw [hpow3]; ring
    _ = M * (X : ℝ) ^ (-δ) := by rw [← Real.rpow_add hXpos]; congr 2; ring

end DensitiesAndConjectures

end Diophantine
