module

public import PaperLib.AlgebraicTopology.Homotopy.Localization
public import PaperLib.AlgebraicTopology.Homotopy.PointedRetract
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
public import TauCeti.Topology.CWComplex.Classical.Sphere.MappingCone

import Mathlib.Data.Nat.GCD.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Topological Moore Spaces and Eilenberg–MacLane Product Spaces

Explicit point-set constructions of two foundational building blocks of unstable homotopy theory:

1. **Topological Moore spaces**: `TauCeti.MooreSpace2 m` is the mapping cone
   `S¹ ∪_{z ↦ z^m} D²` built directly from `TauCeti.sphereMappingCone` on the Euclidean unit
   circle `S(ℝ²)` via the isometric identification `Complex.orthonormalBasisOneI.repr`, hence
   automatically compact, Hausdorff, nontrivial, and of finite CW type (`TauCeti.FiniteCWType`).
   Its `n`-fold reduced suspension `TauCeti.MooreSpace n m := Σⁿ (MooreSpace2 m)` realizes the
   classical Moore space `P^{n + 2}(m) = M(ℤ/mℤ, n + 1)` with canonical suspension homeomorphisms
   `Σ P^{n + 2}(m) ≃ₜ P^{n + 3}(m)` and `Σᵏ P^{n + 2}(m) ≃ₜ P^{n + k + 2}(m)`.
2. **Eilenberg–MacLane product spaces**: for any sequence of abelian groups `A : ℕ → Type`,
   `TauCeti.emProductSpace A := ∀ k : ℕ, K(A k, k + 2)` realizes a simply connected, Hausdorff
   pointed space whose degree-`(n + 2)` homotopy abelian group is canonically isomorphic to `A n`
   (`TauCeti.emProductHomotopyAbGroupEquiv`) and whose degrees `0` and `1` vanish. When every
   `Multiplicative (A k)` is `p`-local (in particular, when every `A k` has bounded `p`-power
   torsion), `TauCeti.emProductSpace A` is a `p`-local space
   (`TauCeti.isPLocalSpace_emProductSpace`).

## Main declarations

* **Moore spaces**: `TauCeti.circlePowMap`, `TauCeti.MooreSpace2`, `TauCeti.MooreSpace2.basepoint`,
  `TauCeti.MooreSpace2.instCompactSpace`, `TauCeti.MooreSpace2.instT2Space`,
  `TauCeti.MooreSpace2.instFiniteCWType`, `TauCeti.MooreSpace2.instNontrivial`,
  `TauCeti.MooreSpace`, `TauCeti.MooreSpace.basepoint`, `TauCeti.MooreSpace.instCompactSpace`,
  `TauCeti.MooreSpace.instT2Space`, `TauCeti.MooreSpace.reducedSuspensionHomeomorph`,
  `TauCeti.MooreSpace.iterReducedSuspensionHomeomorph`.
* **`p`-locality of bounded `p`-torsion abelian groups**:
  `Group.isPLocalGroup_multiplicative_of_prime_pow_nsmul`.
* **Eilenberg–MacLane product spaces**: `TauCeti.emFactor`, `TauCeti.emFactorBasepoint`,
  `TauCeti.isEilenbergMacLaneSpace_emFactor`, `TauCeti.emProductSpace`,
  `TauCeti.emProductBasepoint`, `TauCeti.instT2SpaceEmProductSpace`,
  `TauCeti.instPathConnectedSpaceEmProductSpace`,
  `TauCeti.instSubsingletonFundamentalGroupEmProductSpace`,
  `TauCeti.instSimplyConnectedSpaceEmProductSpace`,
  `TauCeti.instSubsingletonHomotopyAbGroupEmProductOne`,
  `TauCeti.emProductHomotopyAbGroupEquiv`, `TauCeti.isPLocalSpace_emProductSpace`,
  `TauCeti.isPLocalSpace_emProductSpace_of_prime_pow_nsmul`.
* **`[Nontrivial]` witnesses**: `TauCeti.mooreSpace2_two_nontrivial_compact`,
  `TauCeti.emProductSpace_zmod2_witness`.
-/

public section

noncomputable section

open Metric Set Topology

namespace Group

/-- Every additive abelian group killed by `p ^ R` for a prime `p` gives a `p`-local
multiplicative group `Multiplicative A`: for any prime `q ≠ p`, `q` is coprime to `p ^ R`, so
Bézout's identity yields an explicit two-sided inverse to `x ↦ q • x`. -/
theorem isPLocalGroup_multiplicative_of_prime_pow_nsmul {A : Type*} [AddCommGroup A]
    {p R : ℕ} (hp : p.Prime) (htors : ∀ x : A, p ^ R • x = 0) :
    IsPLocalGroup p (Multiplicative A) := by
  rw [isPLocalGroup_iff]
  intro q hq hqp
  have hcop : Nat.Coprime q (p ^ R) := (hq.coprime_iff_not_dvd.mpr fun hdvd ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd)).pow_right R
  have hbez : (q : ℤ) * Nat.gcdA q (p ^ R) + (p ^ R : ℤ) * Nat.gcdB q (p ^ R) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab q (p ^ R)
    rw [hcop.gcd_eq_one] at hg
    simpa [Nat.cast_one] using hg.symm
  let invFun : Multiplicative A → Multiplicative A :=
    fun g ↦ Multiplicative.ofAdd (Nat.gcdA q (p ^ R) • Multiplicative.toAdd g)
  have hcancel (a : A) : (q : ℤ) • (Nat.gcdA q (p ^ R) • a) = a := by
    calc (q : ℤ) • (Nat.gcdA q (p ^ R) • a)
        = ((q : ℤ) * Nat.gcdA q (p ^ R)) • a := by rw [mul_smul]
      _ = ((q : ℤ) * Nat.gcdA q (p ^ R) + (p ^ R : ℤ) * Nat.gcdB q (p ^ R)) • a := by
          rw [add_smul, mul_comm (p ^ R : ℤ), mul_smul, mul_smul]
          have hz : ((p ^ R : ℕ) : ℤ) • a = 0 := by rw [natCast_zsmul, htors a]
          have hz' : ((p : ℤ) ^ R) • a = 0 := by simpa [Nat.cast_pow] using hz
          rw [hz', smul_zero, add_zero]
      _ = (1 : ℤ) • a := by rw [hbez]
      _ = a := one_smul ℤ a
  refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun g ↦ ?_, fun g ↦ ?_⟩
  · change Multiplicative.ofAdd (Nat.gcdA q (p ^ R) • Multiplicative.toAdd (g ^ q)) = g
    rw [toAdd_pow, ← natCast_zsmul, ← mul_smul, mul_comm (Nat.gcdA q (p ^ R)), mul_smul,
      hcancel, ofAdd_toAdd]
  · change (Multiplicative.ofAdd (Nat.gcdA q (p ^ R) • Multiplicative.toAdd g)) ^ q = g
    rw [← ofAdd_nsmul, ← natCast_zsmul, hcancel, ofAdd_toAdd]

end Group

namespace TauCeti

/-! ### 1. Topological Moore spaces `P^{n + 2}(m) = Σⁿ (S¹ ∪_{z ↦ z^m} D²)` -/

/-- The degree-`m` power map `z ↦ z ^ m` on the Euclidean unit circle
`S(EuclideanSpace ℝ (Fin 2))`, conjugated by the canonical real isometry
`Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def circlePowMap (m : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun u :=
    ⟨Complex.orthonormalBasisOneI.repr ((Complex.orthonormalBasisOneI.repr.symm u.1) ^ m), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_pow,
        LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp u.2, one_pow]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.orthonormalBasisOneI.repr.continuous.comp
      ((continuous_pow m).comp
        (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val))

/-- The two-dimensional topological Moore space `P²(m) = S¹ ∪_{z ↦ z^m} D²`, realized as a
concrete subset `TauCeti.sphereMappingCone (circlePowMap m)` of
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
def MooreSpace2 (m : ℕ) : Type :=
  sphereMappingCone (circlePowMap m)

namespace MooreSpace2

instance instTopologicalSpace (m : ℕ) : TopologicalSpace (MooreSpace2 m) :=
  inferInstanceAs (TopologicalSpace (sphereMappingCone (circlePowMap m)))

instance instT2Space (m : ℕ) : T2Space (MooreSpace2 m) :=
  inferInstanceAs (T2Space (sphereMappingCone (circlePowMap m)))

/-- Canonical basepoint `(0, 0)` (the center of the attached 2-disk) of `MooreSpace2 m`. -/
def basepoint (m : ℕ) : MooreSpace2 m :=
  ⟨(0, 0), (mem_sphereMappingCone (circlePowMap m)).mpr
    (Or.inr ⟨0, by simp, sphereMappingConeDiskMap_zero (circlePowMap m)⟩)⟩

/-- `MooreSpace2 m` is compact, being the union of continuous images of the compact unit sphere
and closed unit ball of `EuclideanSpace ℝ (Fin 2)`. -/
instance instCompactSpace (m : ℕ) : CompactSpace (MooreSpace2 m) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hset : sphereMappingCone (circlePowMap m) =
      (fun a ↦ (a, (0 : EuclideanSpace ℝ (Fin 2)))) '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        sphereMappingConeDiskMap (circlePowMap m) ''
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext p
    simp [mem_sphereMappingCone]
  rw [hset]
  exact ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image
      (continuous_id.prodMk continuous_const)).union
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image
      (continuous_sphereMappingConeDiskMap (circlePowMap m)))

/-- `MooreSpace2 m` has finite CW type (`TauCeti.FiniteCWType`), equipped with the three-cell
CW structure `TauCeti.sphereMappingConeCWComplex`. -/
instance instFiniteCWType (m : ℕ) : FiniteCWType (MooreSpace2 m) := by
  let _ : CWComplex (sphereMappingCone (circlePowMap m)) :=
    sphereMappingConeCWComplex (by simp : Fintype.card (Fin 2) = 1 + 1) (circlePowMap m)
  have _ : RelCWComplex.Finite (sphereMappingCone (circlePowMap m)) :=
    finite_sphereMappingConeCWComplex (by simp : Fintype.card (Fin 2) = 1 + 1) (circlePowMap m)
  exact FiniteCWType.of_cwComplex (sphereMappingCone (circlePowMap m))

/-- `MooreSpace2 m` is nontrivial for every `m : ℕ`: the disk center `(0, 0)` and the equatorial
point `(e₀, 0)` are distinct points of `P²(m)`. -/
instance instNontrivial (m : ℕ) : Nontrivial (MooreSpace2 m) := by
  let v : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr 1
  have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_one]
  refine ⟨basepoint m, ⟨(v, 0), (mem_sphereMappingCone (circlePowMap m)).mpr
    (Or.inl ⟨v, hv, rfl⟩)⟩, fun h ↦ ?_⟩
  have h1 : (0 : EuclideanSpace ℝ (Fin 2)) = v := congrArg (fun p : MooreSpace2 m ↦ p.1.1) h
  have hnorm : ‖v‖ = 0 := by rw [← h1, norm_zero]
  rw [mem_sphere_zero_iff_norm.mp hv] at hnorm
  exact one_ne_zero hnorm

end MooreSpace2

/-- The topological Moore space `P^{n + 2}(m) = M(ℤ/mℤ, n + 1) = Σⁿ P²(m)`, defined as the
`n`-fold reduced suspension of `TauCeti.MooreSpace2 m`. -/
def MooreSpace (n m : ℕ) : Type :=
  IterReducedSuspension (MooreSpace2 m) (MooreSpace2.basepoint m) n

namespace MooreSpace

instance instTopologicalSpace (n m : ℕ) : TopologicalSpace (MooreSpace n m) :=
  inferInstanceAs
    (TopologicalSpace (IterReducedSuspension (MooreSpace2 m) (MooreSpace2.basepoint m) n))

instance instCompactSpace (n m : ℕ) : CompactSpace (MooreSpace n m) :=
  inferInstanceAs
    (CompactSpace (IterReducedSuspension (MooreSpace2 m) (MooreSpace2.basepoint m) n))

instance instT2Space (n m : ℕ) : T2Space (MooreSpace n m) :=
  inferInstanceAs
    (T2Space (IterReducedSuspension (MooreSpace2 m) (MooreSpace2.basepoint m) n))

/-- Canonical basepoint of `MooreSpace n m`. -/
def basepoint (n m : ℕ) : MooreSpace n m :=
  IterReducedSuspension.basepoint (MooreSpace2.basepoint m) n

/-- Canonical pointed homeomorphism `MooreSpace 0 m ≃ₜ MooreSpace2 m`. -/
def zeroHomeomorph (m : ℕ) : MooreSpace 0 m ≃ₜ MooreSpace2 m :=
  IterReducedSuspension.zeroHomeomorph (MooreSpace2.basepoint m)

@[simp]
theorem zeroHomeomorph_basepoint (m : ℕ) :
    zeroHomeomorph m (basepoint 0 m) = MooreSpace2.basepoint m :=
  IterReducedSuspension.zeroHomeomorph_basepoint (MooreSpace2.basepoint m)

/-- Canonical pointed suspension homeomorphism `Σ P^{n + 2}(m) ≃ₜ P^{n + 3}(m)`. -/
def reducedSuspensionHomeomorph (n m : ℕ) :
    ReducedSuspension (MooreSpace n m) (basepoint n m) ≃ₜ MooreSpace (n + 1) m :=
  (IterReducedSuspension.succHomeomorph (MooreSpace2.basepoint m) n).symm

@[simp]
theorem reducedSuspensionHomeomorph_basepoint (n m : ℕ) :
    reducedSuspensionHomeomorph n m (ReducedSuspension.basepoint (basepoint n m)) =
      basepoint (n + 1) m :=
  IterReducedSuspension.succHomeomorph_symm_basepoint (MooreSpace2.basepoint m) n

/-- Canonical pointed iterated-suspension homeomorphism `Σᵏ P^{n + 2}(m) ≃ₜ P^{n + k + 2}(m)`. -/
def iterReducedSuspensionHomeomorph (n k m : ℕ) :
    IterReducedSuspension (MooreSpace n m) (basepoint n m) k ≃ₜ MooreSpace (n + k) m :=
  IterReducedSuspension.addHomeomorph (MooreSpace2.basepoint m) n k

@[simp]
theorem iterReducedSuspensionHomeomorph_basepoint (n k m : ℕ) :
    iterReducedSuspensionHomeomorph n k m (IterReducedSuspension.basepoint (basepoint n m) k) =
      basepoint (n + k) m :=
  IterReducedSuspension.addHomeomorph_basepoint (MooreSpace2.basepoint m) n k

end MooreSpace

/-! ### 2. Eilenberg–MacLane product spaces `∏_{k ≥ 0} K(A k, k + 2)` -/

/-- Chosen Hausdorff Eilenberg–MacLane space `K(A k, k + 2)` for the `k`-th factor of an
abelian-group sequence `A : ℕ → Type`. -/
@[expose] def emFactor (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (k : ℕ) : Type :=
  (exists_isEilenbergMacLaneSpace (A k) k).choose

/-- Topology on `TauCeti.emFactor A k`. -/
instance instTopologicalSpaceEmFactor (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (k : ℕ) :
    TopologicalSpace (emFactor A k) :=
  (exists_isEilenbergMacLaneSpace (A k) k).choose_spec.choose

/-- Chosen basepoint of `TauCeti.emFactor A k`. -/
@[expose] def emFactorBasepoint (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (k : ℕ) :
    emFactor A k :=
  (exists_isEilenbergMacLaneSpace (A k) k).choose_spec.choose_spec.choose

/-- `TauCeti.emFactor A k` is Hausdorff. -/
instance instT2SpaceEmFactor (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (k : ℕ) :
    T2Space (emFactor A k) :=
  (exists_isEilenbergMacLaneSpace (A k) k).choose_spec.choose_spec.choose_spec.1

/-- `TauCeti.emFactor A k` is an Eilenberg–MacLane space `K(Multiplicative (A k), k + 2)`. -/
theorem isEilenbergMacLaneSpace_emFactor (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (k : ℕ) :
    IsEilenbergMacLaneSpace (Multiplicative (A k)) (k + 2) (emFactor A k)
      (emFactorBasepoint A k) :=
  (exists_isEilenbergMacLaneSpace (A k) k).choose_spec.choose_spec.choose_spec.2

/-- `TauCeti.emFactor A k` is path-connected. -/
instance instPathConnectedSpaceEmFactor (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (k : ℕ) :
    PathConnectedSpace (emFactor A k) :=
  (isEilenbergMacLaneSpace_emFactor A k).pathConnectedSpace

/-- The **Eilenberg–MacLane product space** `∏_{k : ℕ} K(A k, k + 2)` realizing any prescribed
sequence of higher homotopy groups `A : ℕ → Type` in degrees `k + 2 ≥ 2`. -/
def emProductSpace (A : ℕ → Type) [∀ k, AddCommGroup (A k)] : Type :=
  ∀ k : ℕ, emFactor A k

/-- Product topology on `TauCeti.emProductSpace A`. -/
instance instTopologicalSpaceEmProductSpace (A : ℕ → Type) [∀ k, AddCommGroup (A k)] :
    TopologicalSpace (emProductSpace A) :=
  inferInstanceAs (TopologicalSpace (∀ k : ℕ, emFactor A k))

/-- Canonical basepoint of `TauCeti.emProductSpace A`. -/
def emProductBasepoint (A : ℕ → Type) [∀ k, AddCommGroup (A k)] : emProductSpace A :=
  fun k ↦ emFactorBasepoint A k

/-- `TauCeti.emProductSpace A` is Hausdorff. -/
instance instT2SpaceEmProductSpace (A : ℕ → Type) [∀ k, AddCommGroup (A k)] :
    T2Space (emProductSpace A) :=
  inferInstanceAs (T2Space (∀ k : ℕ, emFactor A k))

/-- `TauCeti.emProductSpace A` is path-connected. -/
instance instPathConnectedSpaceEmProductSpace (A : ℕ → Type) [∀ k, AddCommGroup (A k)] :
    PathConnectedSpace (emProductSpace A) :=
  inferInstanceAs (PathConnectedSpace (∀ k : ℕ, emFactor A k))

/-- `TauCeti.emProductSpace A` has trivial fundamental group. -/
instance instSubsingletonFundamentalGroupEmProductSpace (A : ℕ → Type)
    [∀ k, AddCommGroup (A k)] :
    Subsingleton (FundamentalGroup (emProductSpace A) (emProductBasepoint A)) := by
  have hpi : Subsingleton (∀ k : ℕ, FundamentalGroup (emFactor A k) (emFactorBasepoint A k)) := by
    refine ⟨fun f g ↦ funext fun k ↦ ?_⟩
    have _ : Subsingleton (π_ 1 (emFactor A k) (emFactorBasepoint A k)) :=
      (isEilenbergMacLaneSpace_emFactor A k).subsingleton_homotopyGroup (by omega)
    have _ : Subsingleton (FundamentalGroup (emFactor A k) (emFactorBasepoint A k)) :=
      (HomotopyGroup.pi1MulEquivFundamentalGroup (X := emFactor A k)
        (x := emFactorBasepoint A k)).surjective.subsingleton
    exact Subsingleton.elim (f k) (g k)
  exact (FundamentalGroup.piMulEquiv (X := fun k ↦ emFactor A k)
    (fun k ↦ emFactorBasepoint A k)).injective.subsingleton

/-- `TauCeti.emProductSpace A` is simply connected. -/
instance instSimplyConnectedSpaceEmProductSpace (A : ℕ → Type) [∀ k, AddCommGroup (A k)] :
    SimplyConnectedSpace (emProductSpace A) :=
  simplyConnectedSpace_of_subsingleton_fundamentalGroup (emProductBasepoint A)

/-- Degree-`1` homotopy abelian group of `emProductSpace A` is a subsingleton. -/
instance instSubsingletonHomotopyAbGroupEmProductOne (A : ℕ → Type) [∀ k, AddCommGroup (A k)] :
    Subsingleton (homotopyAbGroup (emProductSpace A) (emProductBasepoint A) 1) := by
  have hsub : Subsingleton (Additive (Group.Abelianization
      (FundamentalGroup (emProductSpace A) (emProductBasepoint A)))) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Additive.rec with | ofMul a =>
    induction b using Additive.rec with | ofMul b =>
    induction a using QuotientGroup.induction_on with | H g₁ =>
    induction b using QuotientGroup.induction_on with | H g₂ =>
    rw [Subsingleton.elim g₁ g₂]
  exact (homotopyAbGroupOneAddEquiv (emProductSpace A)
    (emProductBasepoint A)).injective.subsingleton

private def piUniqueCoordMulEquiv {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (n : ι)
    (hsub : ∀ k, k ≠ n → Subsingleton (G k)) : (∀ k, G k) ≃* G n where
  toFun f := f n
  invFun x k := by
    classical
    exact if h : k = n then h ▸ x else 1
  left_inv f := funext fun k ↦ by
    classical
    by_cases h : k = n
    · subst h; simp
    · simp only [dite_eq_right h]
      have _ : Subsingleton (G k) := hsub k h
      exact Subsingleton.elim _ _
  right_inv x := by classical simp
  map_mul' _ _ := rfl

/-- Multiplicative isomorphism `π_{n + 2}(emProductSpace A) ≃* Multiplicative (A n)`. -/
def emProductHomotopyGroupMulEquiv (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (n : ℕ) :
    π_ (n + 2) (emProductSpace A) (emProductBasepoint A) ≃* Multiplicative (A n) :=
  let ePi : π_ (n + 2) (emProductSpace A) (emProductBasepoint A) ≃*
      ∀ k : ℕ, π_ (n + 2) (emFactor A k) (emFactorBasepoint A k) :=
    HomotopyGroup.piMulEquiv (N := Fin (n + 2)) (Z := fun k ↦ emFactor A k)
      (fun k ↦ emFactorBasepoint A k)
  (ePi.trans
    (piUniqueCoordMulEquiv (fun k ↦ π_ (n + 2) (emFactor A k) (emFactorBasepoint A k)) n
      fun k hkn ↦ (isEilenbergMacLaneSpace_emFactor A k).subsingleton_homotopyGroup
        (by omega))).trans
    (isEilenbergMacLaneSpace_emFactor A n).nonempty_homotopyGroupMulEquiv.some

/-- **Prescribed higher homotopy groups of `emProductSpace A`**: for every `n : ℕ`,
`homotopyAbGroup (emProductSpace A) (emProductBasepoint A) (n + 2) ≃+ A n`. -/
def emProductHomotopyAbGroupEquiv (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (n : ℕ) :
    homotopyAbGroup (emProductSpace A) (emProductBasepoint A) (n + 2) ≃+ A n :=
  ((homotopyAbGroupSuccSuccAddEquiv (emProductSpace A) (emProductBasepoint A) n).trans
    (emProductHomotopyGroupMulEquiv A n).toAdditive).trans
    { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
      invFun := fun a ↦ Additive.ofMul (Multiplicative.ofAdd a)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- **`p`-locality of Eilenberg–MacLane products**: if `Multiplicative (A k)` is a `p`-local
group for every `k : ℕ`, then `(emProductSpace A, emProductBasepoint A)` is a `p`-local space. -/
theorem isPLocalSpace_emProductSpace {p : ℕ} (A : ℕ → Type) [∀ k, AddCommGroup (A k)]
    (hloc : ∀ k, Group.IsPLocalGroup p (Multiplicative (A k))) :
    TopologicalSpace.IsPLocalSpace p (emProductSpace A) (emProductBasepoint A) := by
  rw [TopologicalSpace.isPLocalSpace_iff]
  refine ⟨Group.isPLocalGroup_of_subsingleton p, fun n ↦ ?_⟩
  cases n with
  | zero =>
    have _ : Subsingleton (π_ 1 (emProductSpace A) (emProductBasepoint A)) :=
      (HomotopyGroup.pi1MulEquivFundamentalGroup (X := emProductSpace A)
        (x := emProductBasepoint A)).injective.subsingleton
    exact Group.isPLocalGroup_of_subsingleton p
  | succ m =>
    exact (Group.isPLocalGroup_congr (emProductHomotopyGroupMulEquiv A m)).mpr (hloc m)

/-- **Bounded `p`-torsion `p`-locality corollary**: if `p` is prime and every `A k` has bounded
`p`-power exponent `p ^ R_k • x = 0`, then `emProductSpace A` is a `p`-local space. -/
theorem isPLocalSpace_emProductSpace_of_prime_pow_nsmul {p : ℕ} (hp : p.Prime)
    (A : ℕ → Type) [∀ k, AddCommGroup (A k)]
    (htors : ∀ k, ∃ R : ℕ, ∀ x : A k, p ^ R • x = 0) :
    TopologicalSpace.IsPLocalSpace p (emProductSpace A) (emProductBasepoint A) :=
  isPLocalSpace_emProductSpace A fun k ↦
    let ⟨_, hR⟩ := htors k
    Group.isPLocalGroup_multiplicative_of_prime_pow_nsmul hp hR

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

/-- Non-vacuity witness for Moore spaces: `P²(2) = ℝP²` is compact, Hausdorff, finite CW, and
nontrivial. -/
theorem mooreSpace2_two_nontrivial_compact :
    Nontrivial (MooreSpace2 2) ∧ CompactSpace (MooreSpace2 2) ∧ T2Space (MooreSpace2 2) ∧
      FiniteCWType (MooreSpace2 2) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Non-vacuity witness for Eilenberg–MacLane products: `∏_{k ≥ 0} K(ℤ/2ℤ, k + 2)` is
Hausdorff, simply connected, `2`-local, and has nontrivial `π₂ ≃+ ℤ/2ℤ`. -/
theorem emProductSpace_zmod2_witness :
    let X := emProductSpace (fun _ : ℕ ↦ ZMod 2)
    let x₀ := emProductBasepoint (fun _ : ℕ ↦ ZMod 2)
    T2Space X ∧ SimplyConnectedSpace X ∧ TopologicalSpace.IsPLocalSpace 2 X x₀ ∧
      Nontrivial (homotopyAbGroup X x₀ 2) := by
  refine ⟨inferInstance, inferInstance,
    isPLocalSpace_emProductSpace_of_prime_pow_nsmul Nat.prime_two (fun _ ↦ ZMod 2)
      (fun _ ↦ ⟨1, fun x ↦ by
        rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩), ?_⟩
  exact (emProductHomotopyAbGroupEquiv (fun _ : ℕ ↦ ZMod 2) 0).symm.injective.nontrivial

end TauCeti
