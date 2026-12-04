module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
public import TauCeti.AlgebraicTopology.EilenbergMacLane.OneDimensional
public import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
public import TauCeti.Topology.Homotopy.HomotopyGroup.IteratedLoopSpace.Basic
public import TauCeti.Topology.Homotopy.IteratedLoopSpace.Homeomorph
public import TauCeti.Topology.Homotopy.SerreFibration.Section

import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.SerreFibration.Connected

/-!
# Eilenberg–Mac Lane Delooping, Rigidity, and Serre Fibration Recognition

Weak homotopy and homeomorphism invariance, contractibility dichotomy, degree and abelian
rigidity, iterated loop delooping, and Serre fibration extensions for Eilenberg–Mac Lane spaces.

## Main declarations

- `ContinuousMap.IsWeakHomotopyEquivalence.isEilenbergMacLaneSpace_iff`,
  `Homeomorph.isEilenbergMacLaneSpace_iff`, `TauCeti.isEilenbergMacLaneSpace_iff_isNConnected`
- `TauCeti.isEilenbergMacLaneSpace_iff_subsingleton_of_contractibleSpace`,
  `TauCeti.isEilenbergMacLaneSpace_iff_contractibleSpace_of_subsingleton`,
  `TauCeti.isEilenbergMacLaneSpace_and_iff_of_ne`,
  `TauCeti.IsEilenbergMacLaneSpace.degree_eq_of_nontrivial`,
  `TauCeti.IsEilenbergMacLaneSpace.mul_comm_of_two_le`,
  `TauCeti.IsEilenbergMacLaneSpace.commGroupOfTwoLe`
- `TauCeti.BasedTopologicalSpace.zerothHomotopyIteratedLoopSpaceEquiv`,
  `TauCeti.isEilenbergMacLaneSpace_iteratedLoopSpace_iff`,
  `TauCeti.isEilenbergMacLaneSpace_genLoopSpace_iff`
- `TauCeti.TopCat.fibrationBoundaryMulEquiv`,
  `TauCeti.TopCat.isEilenbergMacLaneSpace_base_iff_fiber`,
  `TauCeti.TopCat.sameDegreeQuotientMulEquiv`, `TauCeti.TopCat.splitFibrationHomotopyGroupMulEquiv`,
  `TauCeti.TopCat.isEilenbergMacLaneSpace_prod_of_section`,
  `TauCeti.TopCat.not_isEilenbergMacLaneSpace_total_of_separated_degrees`
-/

public section
noncomputable section
open scoped Topology Topology.Homotopy ContinuousMap
open CategoryTheory
universe u v w w'

/-! ### 1. Weak homotopy and homeomorphism invariance and connectivity characterization -/

namespace ContinuousMap.IsWeakHomotopyEquivalence
variable {G : Type u} [Group G] {n : ℕ}
  {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)}

private def homotopyGroupMulEquivOfEq (hf : f.IsWeakHomotopyEquivalence) (hxy : f x = y)
    (k : ℕ) [NeZero k] : π_ k X x ≃* π_ k Y y :=
  hxy ▸ MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin k) f rfl) (hf.bijective k x)

private theorem pathConnectedSpace_iff_of_eq (hf : f.IsWeakHomotopyEquivalence) (hxy : f x = y) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  rw [TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x,
    TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y, ← hxy]
  exact (Equiv.ofBijective _ (hf.bijective 0 x)).subsingleton_congr

/-- Weak homotopy invariance of $K(G, n)$ spaces ($n \ge 1$) along $f$ with $f(x) = y$. -/
theorem isEilenbergMacLaneSpace_iff [NeZero n] (hf : f.IsWeakHomotopyEquivalence) (hxy : f x = y) :
    TauCeti.IsEilenbergMacLaneSpace G n X x ↔ TauCeti.IsEilenbergMacLaneSpace G n Y y := by
  rw [TauCeti.isEilenbergMacLaneSpace_iff, TauCeti.isEilenbergMacLaneSpace_iff,
    hf.pathConnectedSpace_iff_of_eq hxy]
  refine and_congr_right fun _ ↦ and_congr
    (forall_congr' fun k ↦ imp_congr_right fun hk0 ↦ imp_congr_right fun _ ↦ ?_) ?_
  · have : NeZero k := ⟨hk0⟩; exact (hf.homotopyGroupMulEquivOfEq hxy k).toEquiv.subsingleton_congr
  · let φ := hf.homotopyGroupMulEquivOfEq hxy n
    exact ⟨fun ⟨e⟩ ↦ ⟨φ.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨φ.trans e⟩⟩

/-- Weak homotopy invariance of $K(G, 1)$ spaces along $f \colon X \to Y$ with $f(x) = y$. -/
theorem isEilenbergMacLaneSpaceOne_iff (hf : f.IsWeakHomotopyEquivalence) (hxy : f x = y) :
    TauCeti.IsEilenbergMacLaneSpaceOne G X x ↔ TauCeti.IsEilenbergMacLaneSpaceOne G Y y :=
  TauCeti.isEilenbergMacLaneSpace_one_iff.symm.trans
    ((hf.isEilenbergMacLaneSpace_iff hxy).trans TauCeti.isEilenbergMacLaneSpace_one_iff)
end ContinuousMap.IsWeakHomotopyEquivalence

namespace Homeomorph
variable {G : Type u} [Group G] {n : ℕ}
  {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphism invariance of asphericity at arbitrary basepoints $x \in X$ and $y \in Y$. -/
theorem isAspherical_iff (h : X ≃ₜ Y) (x : X) (y : Y) :
    TauCeti.IsAspherical X x ↔ TauCeti.IsAspherical Y y :=
  ⟨(·.of_homotopyEquiv h.toHomotopyEquiv y), (·.of_homotopyEquiv h.symm.toHomotopyEquiv x)⟩

/-- Homeomorphism invariance of $K(G, 1)$ spaces at arbitrary basepoints $x \in X$ and $y \in Y$. -/
theorem isEilenbergMacLaneSpaceOne_iff (h : X ≃ₜ Y) (x : X) (y : Y) :
    TauCeti.IsEilenbergMacLaneSpaceOne G X x ↔ TauCeti.IsEilenbergMacLaneSpaceOne G Y y :=
  ⟨(·.of_homotopyEquiv h.toHomotopyEquiv y), (·.of_homotopyEquiv h.symm.toHomotopyEquiv x)⟩

/-- Homeomorphism invariance of $K(G, n)$ spaces ($n \ge 1$) at arbitrary basepoints $x, y$. -/
theorem isEilenbergMacLaneSpace_iff [NeZero n] (h : X ≃ₜ Y) (x : X) (y : Y) :
    TauCeti.IsEilenbergMacLaneSpace G n X x ↔ TauCeti.IsEilenbergMacLaneSpace G n Y y :=
  ⟨(·.of_homotopyEquiv h.toHomotopyEquiv y), (·.of_homotopyEquiv h.symm.toHomotopyEquiv x)⟩
end Homeomorph

namespace TauCeti

section InvarianceAndConnectivity
variable {G : Type u} [Group G] {n : ℕ}
  {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- Forward transfer of asphericity along a pointed weak homotopy equivalence. -/
theorem IsAspherical.of_isWeakHomotopyEquivalence (hX : IsAspherical X x) {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (hxy : f x = y) : IsAspherical Y y :=
  hxy ▸ (hf.isAspherical_iff x).mp hX

/-- Forward transfer of asphericity along a homeomorphism to any target basepoint. -/
theorem IsAspherical.of_homeomorph (hX : IsAspherical X x) (h : X ≃ₜ Y) (y : Y) :
    IsAspherical Y y := (h.isAspherical_iff x y).mp hX

/-- Forward transfer of the $K(G, 1)$ property along a pointed weak homotopy equivalence. -/
theorem IsEilenbergMacLaneSpaceOne.of_isWeakHomotopyEquivalence
    (hX : IsEilenbergMacLaneSpaceOne G X x) {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence)
    (hxy : f x = y) : IsEilenbergMacLaneSpaceOne G Y y :=
  (hf.isEilenbergMacLaneSpaceOne_iff hxy).mp hX

/-- Forward transfer of the $K(G, 1)$ property along a homeomorphism to any target basepoint. -/
theorem IsEilenbergMacLaneSpaceOne.of_homeomorph (hX : IsEilenbergMacLaneSpaceOne G X x)
    (h : X ≃ₜ Y) (y : Y) : IsEilenbergMacLaneSpaceOne G Y y :=
  (h.isEilenbergMacLaneSpaceOne_iff x y).mp hX

/-- Forward transfer of the $K(G, n)$ property ($n \ge 1$) along a pointed weak equivalence. -/
theorem IsEilenbergMacLaneSpace.of_isWeakHomotopyEquivalence [NeZero n]
    (hX : IsEilenbergMacLaneSpace G n X x) {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (hxy : f x = y) : IsEilenbergMacLaneSpace G n Y y :=
  (hf.isEilenbergMacLaneSpace_iff hxy).mp hX

/-- Forward transfer of the $K(G, n)$ property ($n \ge 1$) along a homeomorphism to any $y$. -/
theorem IsEilenbergMacLaneSpace.of_homeomorph [NeZero n] (hX : IsEilenbergMacLaneSpace G n X x)
    (h : X ≃ₜ Y) (y : Y) : IsEilenbergMacLaneSpace G n Y y :=
  (h.isEilenbergMacLaneSpace_iff x y).mp hX

/-- $(X, x)$ is $K(G, n)$ iff $X$ is $(n - 1)$-connected, $\pi_k = 1$ ($k > n$), $\pi_n \cong G$. -/
theorem isEilenbergMacLaneSpace_iff_isNConnected [NeZero n] :
    IsEilenbergMacLaneSpace G n X x ↔ TopologicalSpace.IsNConnected (n - 1) X ∧
      (∀ k, n < k → Subsingleton (π_ k X x)) ∧ Nonempty (π_ n X x ≃* G) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  refine ⟨fun h ↦ ⟨TopologicalSpace.isNConnected_iff.mpr ⟨⟨x⟩, fun k hk x₀ ↦
      (h.of_basepoint x₀).subsingleton_homotopyGroup (by omega)⟩,
    fun k hk ↦ h.subsingleton_homotopyGroup (Nat.ne_of_gt hk), h.nonempty_homotopyGroupMulEquiv⟩,
    fun ⟨hconn, hgt, hG⟩ ↦ .mk hconn.pathConnectedSpace (fun k _ hkn ↦ ?_) hG⟩
  rcases lt_trichotomy k n with hlt | rfl | hgt'
  exacts [hconn.subsingleton_homotopyGroup (by omega) x, absurd rfl hkn, hgt k hgt']
end InvarianceAndConnectivity

/-! ### 2. Contractibility dichotomy and degree-group rigidity -/

section ContractibilityAndRigidity
variable {G : Type u} {H : Type v} [Group G] [Group H]
  {m n : ℕ} {X : Type w} [TopologicalSpace X] {x : X}

/-- Every contractible space is aspherical at every basepoint. -/
theorem isAspherical_of_contractibleSpace [ContractibleSpace X] (x : X) : IsAspherical X x :=
  (ContractibleSpace.hequiv PUnit.{1} X).elim fun e ↦
    (IsAspherical.mk (x := PUnit.unit) inferInstance fun _ ↦ inferInstance).of_homotopyEquiv e x

/-- On a contractible space $X$, $(X, x)$ is $K(G, n)$ ($n \ge 1$) iff $G$ is trivial. -/
theorem isEilenbergMacLaneSpace_iff_subsingleton_of_contractibleSpace [NeZero n]
    [ContractibleSpace X] : IsEilenbergMacLaneSpace G n X x ↔ Subsingleton G := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{1}
  obtain ⟨φ⟩ := nonempty_homotopyGroupMulEquiv_of_homotopyEquiv (N := Fin n) e x PUnit.unit
  have hsub : Subsingleton (π_ n X x) := φ.toEquiv.subsingleton_congr.mpr inferInstance
  exact ⟨fun h ↦ h.nonempty_homotopyGroupMulEquiv.elim fun ψ ↦ ψ.toEquiv.subsingleton_congr.mp hsub,
    fun _ ↦ (IsEilenbergMacLaneSpace.mk inferInstance (fun _ _ _ ↦ inferInstance)
      ⟨MulEquiv.ofBijective (1 : π_ n PUnit.{1} PUnit.unit →* G)
        (Function.bijective_of_subsingleton' _)⟩).of_homotopyEquiv e.symm x⟩

/-- On a contractible space $X$, $(X, x)$ is $K(G, 1)$ iff $G$ is trivial. -/
theorem isEilenbergMacLaneSpaceOne_iff_subsingleton_of_contractibleSpace [ContractibleSpace X] :
    IsEilenbergMacLaneSpaceOne G X x ↔ Subsingleton G :=
  isEilenbergMacLaneSpace_one_iff.symm.trans
    isEilenbergMacLaneSpace_iff_subsingleton_of_contractibleSpace

/-- Every contractible space is of type $K(1, n)$ (`PUnit`) in every positive degree $n \ge 1$. -/
theorem isEilenbergMacLaneSpace_punit_of_contractibleSpace (n : ℕ) [NeZero n]
    [ContractibleSpace X] (x : X) : IsEilenbergMacLaneSpace PUnit.{u + 1} n X x :=
  isEilenbergMacLaneSpace_iff_subsingleton_of_contractibleSpace.mpr inferInstance

/-- For trivial $G$ ($n \ge 1$), $(X, x)$ is $K(G, n)$ iff $X$ is weakly contractible. -/
theorem isEilenbergMacLaneSpace_iff_of_subsingleton [NeZero n] [Subsingleton G] :
    IsEilenbergMacLaneSpace G n X x ↔ PathConnectedSpace X ∧ ∀ k ≠ 0, Subsingleton (π_ k X x) := by
  refine ⟨fun h ↦ ⟨h.pathConnectedSpace, fun k _ ↦ ?_⟩, fun ⟨hpc, hsub⟩ ↦ ?_⟩
  · rcases eq_or_ne k n with rfl | hkn
    exacts [h.nonempty_homotopyGroupMulEquiv.elim fun φ ↦
      φ.toEquiv.subsingleton_congr.mpr inferInstance, h.subsingleton_homotopyGroup hkn]
  · have : Subsingleton (π_ n X x) := hsub n (NeZero.ne n)
    exact .mk hpc (fun k hk0 _ ↦ hsub k hk0)
      ⟨MulEquiv.ofBijective (1 : π_ n X x →* G) (Function.bijective_of_subsingleton' _)⟩

/-- For trivial $G$, $n \ge 1$, and CW-type $X$, $(X, x)$ is $K(G, n)$ iff $X$ is contractible. -/
theorem isEilenbergMacLaneSpace_iff_contractibleSpace_of_subsingleton [NeZero n]
    [Subsingleton G] [CWType X] : IsEilenbergMacLaneSpace G n X x ↔ ContractibleSpace X :=
  ⟨fun h ↦ let ⟨hpc, hsub⟩ := isEilenbergMacLaneSpace_iff_of_subsingleton.mp h
    @contractibleSpace_of_subsingleton_homotopyGroup X _ _ hpc x fun k ↦
      hsub (k + 1) (Nat.succ_ne_zero k),
   fun hcontr ↦ (@isEilenbergMacLaneSpace_iff_subsingleton_of_contractibleSpace
      G _ n X _ x _ hcontr).mpr inferInstance⟩

/-- If $(X, x)$ is simultaneously of type $K(G, n)$ and of type $K(H, n)$, then $G \cong H$. -/
theorem IsEilenbergMacLaneSpace.nonempty_mulEquiv [NeZero n]
    (hG : IsEilenbergMacLaneSpace G n X x) (hH : IsEilenbergMacLaneSpace H n X x) :
    Nonempty (G ≃* H) :=
  hG.nonempty_homotopyGroupMulEquiv.elim fun eG ↦
    hH.nonempty_homotopyGroupMulEquiv.map eG.symm.trans

/-- If $(X, x)$ is simultaneously of type $K(G, 1)$ and of type $K(H, 1)$, then $G \cong H$. -/
theorem IsEilenbergMacLaneSpaceOne.nonempty_mulEquiv (hG : IsEilenbergMacLaneSpaceOne G X x)
    (hH : IsEilenbergMacLaneSpaceOne H X x) : Nonempty (G ≃* H) :=
  (isEilenbergMacLaneSpace_one_iff.mpr hG).nonempty_mulEquiv
    (isEilenbergMacLaneSpace_one_iff.mpr hH)

/-- Cross-degree dichotomy for $m \ne n$ ($m, n \ge 1$). -/
theorem isEilenbergMacLaneSpace_and_iff_of_ne [NeZero m] [NeZero n] (hmn : m ≠ n) :
    (IsEilenbergMacLaneSpace G m X x ∧ IsEilenbergMacLaneSpace H n X x) ↔
      Subsingleton G ∧ Subsingleton H ∧ PathConnectedSpace X ∧
        ∀ k ≠ 0, Subsingleton (π_ k X x) := by
  refine ⟨fun ⟨hG, hH⟩ ↦ ?_, fun ⟨_, _, hpc, hπ⟩ ↦
    ⟨isEilenbergMacLaneSpace_iff_of_subsingleton.mpr ⟨hpc, hπ⟩,
     isEilenbergMacLaneSpace_iff_of_subsingleton.mpr ⟨hpc, hπ⟩⟩⟩
  have hsubG : Subsingleton G := hG.nonempty_homotopyGroupMulEquiv.elim fun eG ↦
    eG.toEquiv.subsingleton_congr.mp (hH.subsingleton_homotopyGroup hmn)
  have hsubH : Subsingleton H := hH.nonempty_homotopyGroupMulEquiv.elim fun eH ↦
    eH.toEquiv.subsingleton_congr.mp (hG.subsingleton_homotopyGroup hmn.symm)
  obtain ⟨hpc, hπ⟩ := isEilenbergMacLaneSpace_iff_of_subsingleton.mp hG
  exact ⟨hsubG, hsubH, hpc, hπ⟩

/-- Degree uniqueness: if $G$ is nontrivial and $(X, x)$ is $K(G, m)$ and $K(H, n)$, $m = n$. -/
theorem IsEilenbergMacLaneSpace.degree_eq_of_nontrivial [NeZero m] [NeZero n] [Nontrivial G]
    (hG : IsEilenbergMacLaneSpace G m X x) (hH : IsEilenbergMacLaneSpace H n X x) : m = n :=
  Classical.byContradiction fun hmn ↦
    not_subsingleton G ((isEilenbergMacLaneSpace_and_iff_of_ne hmn).mp ⟨hG, hH⟩).1

/-- If $G$ is nontrivial and $(X, x)$ is $K(G, n)$, then $(X, x)$ is not $K(H, m)$ for $m \ne n$. -/
theorem IsEilenbergMacLaneSpace.not_isEilenbergMacLaneSpace_of_ne [NeZero m] [NeZero n]
    [Nontrivial G] (hG : IsEilenbergMacLaneSpace G n X x) (hmn : m ≠ n) :
    ¬ IsEilenbergMacLaneSpace H m X x := fun hH ↦ hmn (hG.degree_eq_of_nontrivial hH).symm

/-- If $G$ is nontrivial and $(X, x)$ is $K(G, n)$ ($n \ge 1$), then $X$ is not contractible. -/
theorem IsEilenbergMacLaneSpace.not_contractibleSpace_of_nontrivial [NeZero n] [Nontrivial G]
    (hG : IsEilenbergMacLaneSpace G n X x) : ¬ ContractibleSpace X := fun hcontr ↦
  not_subsingleton G
    ((@isEilenbergMacLaneSpace_iff_subsingleton_of_contractibleSpace G _ n X _ x _ hcontr).mp hG)
end ContractibilityAndRigidity

/-! ### 3. Higher-degree abelian rigidity -/

section HigherAbelianRigidity
variable {G : Type u} [Group G] {n : ℕ}

/-- If $(X, x)$ is of type $K(G, n)$ with $n \ge 2$, then $a * b = b * a$ for all $a, b \in G$. -/
theorem IsEilenbergMacLaneSpace.mul_comm_of_two_le [NeZero n] {X : Type v} [TopologicalSpace X]
    {x : X} (h : IsEilenbergMacLaneSpace G n X x) (hn : 2 ≤ n) (a b : G) : a * b = b * a := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨φ⟩ := h.nonempty_homotopyGroupMulEquiv
  rw [← φ.apply_symm_apply a, ← φ.apply_symm_apply b, ← map_mul, mul_comm (φ.symm a), map_mul]

/-- `CommGroup` structure on $G$ extending `Group G` when $(X, x)$ is $K(G, n)$ ($n \ge 2$). -/
@[instance_reducible] def IsEilenbergMacLaneSpace.commGroupOfTwoLe [NeZero n] {X : Type v}
    [TopologicalSpace X] {x : X} (h : IsEilenbergMacLaneSpace G n X x) (hn : 2 ≤ n) :
    CommGroup G := { ‹Group G› with mul_comm := h.mul_comm_of_two_le hn }

/-- The underlying `Group` of `commGroupOfTwoLe` is definitionally the given `Group G`. -/
@[simp] theorem IsEilenbergMacLaneSpace.commGroupOfTwoLe_toGroup [NeZero n] {X : Type v}
    [TopologicalSpace X] {x : X} (h : IsEilenbergMacLaneSpace G n X x) (hn : 2 ≤ n) :
    (h.commGroupOfTwoLe hn).toGroup = ‹Group G› := (rfl)

/-- If $a * b \ne b * a$ in $G$, then no based space $(X, x)$ is $K(G, n)$ for $n \ge 2$. -/
theorem not_isEilenbergMacLaneSpace_of_mul_ne [NeZero n] {a b : G} (hab : a * b ≠ b * a)
    (hn : 2 ≤ n) (X : Type v) [TopologicalSpace X] (x : X) :
    ¬ IsEilenbergMacLaneSpace G n X x := fun h ↦ hab (h.mul_comm_of_two_le hn a b)

/-- A non-abelian group $G$ ($a * b \ne b * a$) has no $K(G, n)$ ($n \ge 2$) yet has a $K(G, 1)$. -/
theorem not_isEilenbergMacLaneSpace_and_exists_one_of_mul_ne {a b : G} (hab : a * b ≠ b * a) :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (X : Type v) [TopologicalSpace X] (x : X),
      ¬ IsEilenbergMacLaneSpace G n X x) ∧
      ∃ (X : Type u) (_ : TopologicalSpace X) (x : X), LocallyPathConnectedSpace X ∧
        SemilocallySimplyConnectedSpace X ∧ IsEilenbergMacLaneSpaceOne G X x :=
  ⟨fun _ _ hn X _ x ↦ not_isEilenbergMacLaneSpace_of_mul_ne hab hn X x,
   exists_isEilenbergMacLaneSpaceOne G⟩
end HigherAbelianRigidity

/-! ### 4. Iterated loop and cube-loop delooping, critical $\pi_0$, and over-looping -/

namespace BasedTopologicalSpace
/-- Canonical bijection $\pi_0(\Omega^{[d]} X) \simeq \pi_d(X, x_0)$ for iterated loop spaces. -/
def zerothHomotopyIteratedLoopSpaceEquiv (d : ℕ) (X : BasedTopologicalSpace.{u}) :
    ZerothHomotopy (X.iteratedLoopSpace d).carrier ≃ π_ d X.carrier X.basepoint :=
  (X.iteratedLoopSpaceHomeomorph d).zerothHomotopyCongr.trans HomotopyGroup.zerothHomotopyEquiv

/-- Definitional expansion of `BasedTopologicalSpace.zerothHomotopyIteratedLoopSpaceEquiv`. -/
theorem zerothHomotopyIteratedLoopSpaceEquiv_def (d : ℕ) (X : BasedTopologicalSpace.{u}) :
    X.zerothHomotopyIteratedLoopSpaceEquiv d = (X.iteratedLoopSpaceHomeomorph
      d).zerothHomotopyCongr.trans HomotopyGroup.zerothHomotopyEquiv := (rfl)

/-- Action of `zerothHomotopyIteratedLoopSpaceEquiv` on the $\pi_0$-class of an iterated loop. -/
@[simp, grind =] theorem zerothHomotopyIteratedLoopSpaceEquiv_mk (d : ℕ)
    (X : BasedTopologicalSpace.{u}) (γ : (X.iteratedLoopSpace d).carrier) :
    X.zerothHomotopyIteratedLoopSpaceEquiv d (ZerothHomotopy.mk γ) =
      ⟦X.iteratedLoopSpaceHomeomorph d γ⟧ := by
  rw [zerothHomotopyIteratedLoopSpaceEquiv_def, Equiv.trans_apply,
    Homeomorph.zerothHomotopyCongr_mk]
  exact HomotopyGroup.zerothHomotopyEquiv_mk (X.iteratedLoopSpaceHomeomorph d γ)

/-- $\Omega^{[d]} X$ is path-connected when $X$ is path-connected and $\pi_j(X) = 1$ ($j \le d$). -/
theorem pathConnectedSpace_iteratedLoopSpace_of_subsingleton (d : ℕ)
    (X : BasedTopologicalSpace.{u}) [PathConnectedSpace X.carrier]
    (hπ : ∀ j, j ≠ 0 → j ≤ d → Subsingleton (π_ j X.carrier X.basepoint)) :
    PathConnectedSpace (X.iteratedLoopSpace d).carrier := by
  refine pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (X.iteratedLoopSpace d).basepoint⟩, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  exacts [(X.zerothHomotopyIteratedLoopSpaceEquiv 0).subsingleton_congr.mpr
      ((pathConnectedSpace_iff_subsingleton_homotopyGroup_zero X.basepoint).mp inferInstance),
    (X.zerothHomotopyIteratedLoopSpaceEquiv d).subsingleton_congr.mpr (hπ d hd0 le_rfl)]
end BasedTopologicalSpace

section IteratedLoopDelooping
variable {G : Type u} [Group G] {n : ℕ} {X : Type v} [TopologicalSpace X] {x : X}

private def piIteratedLoopSpaceShiftMulEquiv [NeZero n] (d : ℕ) (B : BasedTopologicalSpace.{v}) :
    π_ n (B.iteratedLoopSpace d).carrier (B.iteratedLoopSpace d).basepoint ≃*
      π_ (n + d) B.carrier B.basepoint :=
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (HomotopyGroup.congrMulEquiv (finCongr (by omega : n = n - 1 + 1))).trans
    ((B.piIteratedLoopSpaceMulEquiv d (n - 1)).trans
      (HomotopyGroup.congrMulEquiv (finCongr (by omega : n - 1 + 1 + d = n + d))))

/-- Unconditional iterated-loop delooping from $K(G, n + d)$ to $K(G, n)$ ($n \ge 1$). -/
theorem IsEilenbergMacLaneSpace.iteratedLoopSpace [NeZero n] (d : ℕ)
    (h : IsEilenbergMacLaneSpace G (n + d) X x) :
    IsEilenbergMacLaneSpace G n ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).carrier
      ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).basepoint := by
  let B := BasedTopologicalSpace.mk X x
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have := h.pathConnectedSpace
  refine .mk (B.pathConnectedSpace_iteratedLoopSpace_of_subsingleton d fun j _ _ ↦
      h.subsingleton_homotopyGroup (by omega)) (fun k hk0 hkn ↦ ?_)
    (h.nonempty_homotopyGroupMulEquiv.map (piIteratedLoopSpaceShiftMulEquiv d B).trans)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
  exact (B.piIteratedLoopSpaceMulEquiv d m).toEquiv.subsingleton_congr.mpr
    (h.subsingleton_homotopyGroup (by omega))

/-- Unconditional cube-loop delooping from $K(G, n + d)$ to $K(G, n)$ ($n \ge 1$). -/
theorem IsEilenbergMacLaneSpace.genLoopSpace [NeZero n] (d : ℕ)
    (h : IsEilenbergMacLaneSpace G (n + d) X x) :
    IsEilenbergMacLaneSpace G n (Ω^ (Fin d) X x) _root_.GenLoop.const :=
  (h.iteratedLoopSpace d).of_homeomorph
    ((BasedTopologicalSpace.mk X x).iteratedLoopSpaceHomeomorph d) _root_.GenLoop.const

/-- $\Omega^d(X, x)$ is path-connected if $X$ is path-connected and $\pi_j = 1$ ($j \le d$). -/
theorem pathConnectedSpace_genLoopSpace_of_subsingleton (d : ℕ) [PathConnectedSpace X]
    (hπ : ∀ j, j ≠ 0 → j ≤ d → Subsingleton (π_ j X x)) : PathConnectedSpace (Ω^ (Fin d) X x) :=
  have := (BasedTopologicalSpace.mk X x).pathConnectedSpace_iteratedLoopSpace_of_subsingleton d hπ
  ((BasedTopologicalSpace.mk X x).iteratedLoopSpaceHomeomorph d).surjective.pathConnectedSpace
    ((BasedTopologicalSpace.mk X x).iteratedLoopSpaceHomeomorph d).continuous

/-- Bidirectional iterated-loop shift under $d$-connectedness ($n \ge 1$). -/
theorem isEilenbergMacLaneSpace_iteratedLoopSpace_iff [NeZero n] (d : ℕ) [PathConnectedSpace X]
    (hπ : ∀ j, j ≠ 0 → j ≤ d → Subsingleton (π_ j X x)) :
    IsEilenbergMacLaneSpace G n ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).carrier
        ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).basepoint ↔
      IsEilenbergMacLaneSpace G (n + d) X x := by
  let B := BasedTopologicalSpace.mk X x
  refine ⟨fun hL ↦ .mk inferInstance (fun k hk0 hkn ↦ ?_)
      (hL.nonempty_homotopyGroupMulEquiv.map (piIteratedLoopSpaceShiftMulEquiv d B).symm.trans),
    fun hX ↦ hX.iteratedLoopSpace d⟩
  by_cases hkd : k ≤ d
  · exact hπ k hk0 hkd
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + d := ⟨k - d - 1, by omega⟩
    exact (B.piIteratedLoopSpaceMulEquiv d m).toEquiv.subsingleton_congr.mp
      (hL.subsingleton_homotopyGroup (by omega))

/-- Bidirectional cube-loop shift under $d$-connectedness ($n \ge 1$). -/
theorem isEilenbergMacLaneSpace_genLoopSpace_iff [NeZero n] (d : ℕ) [PathConnectedSpace X]
    (hπ : ∀ j, j ≠ 0 → j ≤ d → Subsingleton (π_ j X x)) :
    IsEilenbergMacLaneSpace G n (Ω^ (Fin d) X x) _root_.GenLoop.const ↔
      IsEilenbergMacLaneSpace G (n + d) X x :=
  let B := BasedTopologicalSpace.mk X x
  ((B.iteratedLoopSpaceHomeomorph d).isEilenbergMacLaneSpace_iff
    (B.iteratedLoopSpace d).basepoint _root_.GenLoop.const).symm.trans
    (isEilenbergMacLaneSpace_iteratedLoopSpace_iff d hπ)

/-- Critical $n$-fold loop higher-homotopy vanishing (`iteratedLoopSpace`) for $K(G, n)$. -/
theorem IsEilenbergMacLaneSpace.subsingleton_homotopyGroup_iteratedLoopSpace_self [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) (m : ℕ) :
    Subsingleton (π_ (m + 1) ((BasedTopologicalSpace.mk X x).iteratedLoopSpace n).carrier
      ((BasedTopologicalSpace.mk X x).iteratedLoopSpace n).basepoint) :=
  ((BasedTopologicalSpace.mk X x).piIteratedLoopSpaceMulEquiv n m).toEquiv.subsingleton_congr.mpr
    (h.subsingleton_homotopyGroup (by omega))

/-- Critical $n$-fold loop higher-homotopy vanishing (`GenLoop`) for $K(G, n)$ ($n \ge 1$). -/
theorem IsEilenbergMacLaneSpace.subsingleton_homotopyGroup_genLoopSpace_self [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) (m : ℕ) :
    Subsingleton (π_ (m + 1) (Ω^ (Fin n) X x) _root_.GenLoop.const) :=
  (HomotopyGroup.piLoopSpaceMulEquiv (X := X) (x := x) m n).toEquiv.subsingleton_congr.mpr
    (h.subsingleton_homotopyGroup (by omega))

/-- Critical $n$-fold loop $\pi_0$ bijection: $\pi_0(\Omega^{[n]}(X, x)) \simeq G$ ($n \ge 1$). -/
theorem IsEilenbergMacLaneSpace.nonempty_zerothHomotopy_iteratedLoopSpace_equiv [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) :
    Nonempty (ZerothHomotopy ((BasedTopologicalSpace.mk X x).iteratedLoopSpace n).carrier ≃ G) :=
  h.nonempty_homotopyGroupMulEquiv.map fun e ↦
    ((BasedTopologicalSpace.mk X x).zerothHomotopyIteratedLoopSpaceEquiv n).trans e.toEquiv

/-- Critical $n$-fold loop $\pi_0$ discretization (`GenLoop`): $\pi_0(\Omega^n(X, x)) \simeq G$. -/
theorem IsEilenbergMacLaneSpace.nonempty_zerothHomotopy_genLoopSpace_equiv [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) : Nonempty (ZerothHomotopy (Ω^ (Fin n) X x) ≃ G) :=
  h.nonempty_homotopyGroupMulEquiv.map fun e ↦ HomotopyGroup.zerothHomotopyEquiv.trans e.toEquiv

/-- Over-looping path-connectedness (`iteratedLoopSpace`) when $(X, x)$ is $K(G, n)$ and $n < d$. -/
theorem IsEilenbergMacLaneSpace.pathConnectedSpace_iteratedLoopSpace_of_lt [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) {d : ℕ} (hnd : n < d) :
    PathConnectedSpace ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).carrier :=
  let B := BasedTopologicalSpace.mk X x
  pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk (B.iteratedLoopSpace d).basepoint⟩,
    (B.zerothHomotopyIteratedLoopSpaceEquiv d).subsingleton_congr.mpr
      (h.subsingleton_homotopyGroup (Nat.ne_of_gt hnd))⟩

/-- Over-looping path-connectedness (`GenLoop`) when $(X, x)$ is $K(G, n)$ and $n < d$. -/
theorem IsEilenbergMacLaneSpace.pathConnectedSpace_genLoopSpace_of_lt [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) {d : ℕ} (hnd : n < d) :
    PathConnectedSpace (Ω^ (Fin d) X x) :=
  have := h.pathConnectedSpace_iteratedLoopSpace_of_lt hnd
  ((BasedTopologicalSpace.mk X x).iteratedLoopSpaceHomeomorph d).surjective.pathConnectedSpace
    ((BasedTopologicalSpace.mk X x).iteratedLoopSpaceHomeomorph d).continuous

/-- Over-looping weak contractibility (`iteratedLoopSpace`) for $K(G, n)$ when $n < d$. -/
theorem IsEilenbergMacLaneSpace.subsingleton_homotopyGroup_iteratedLoopSpace_of_lt [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) {d : ℕ} (hnd : n < d) (m : ℕ) :
    Subsingleton (π_ m ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).carrier
      ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).basepoint) := by
  let B := BasedTopologicalSpace.mk X x
  rcases m with _ | m
  exacts [(pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
      (B.iteratedLoopSpace d).basepoint).mp (h.pathConnectedSpace_iteratedLoopSpace_of_lt hnd),
    (B.piIteratedLoopSpaceMulEquiv d m).toEquiv.subsingleton_congr.mpr
      (h.subsingleton_homotopyGroup (by omega))]

/-- Over-looping weak contractibility (`GenLoop`) for $K(G, n)$ when $n < d$. -/
theorem IsEilenbergMacLaneSpace.subsingleton_homotopyGroup_genLoopSpace_of_lt [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) {d : ℕ} (hnd : n < d) (m : ℕ) :
    Subsingleton (π_ m (Ω^ (Fin d) X x) _root_.GenLoop.const) := by
  rcases m with _ | m
  exacts [(pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _root_.GenLoop.const).mp
      (h.pathConnectedSpace_genLoopSpace_of_lt hnd),
    (HomotopyGroup.piLoopSpaceMulEquiv (X := X) (x := x) m d).toEquiv.subsingleton_congr.mpr
      (h.subsingleton_homotopyGroup (by omega))]

/-- Over-looping $K(1, m)$ property (`iteratedLoopSpace`) when $(X, x)$ is $K(G, n)$ and $n < d$. -/
theorem IsEilenbergMacLaneSpace.isEilenbergMacLaneSpace_punit_iteratedLoopSpace_of_lt [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) {d : ℕ} (hnd : n < d) (m : ℕ) [NeZero m] :
    IsEilenbergMacLaneSpace PUnit.{w + 1} m
      ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).carrier
      ((BasedTopologicalSpace.mk X x).iteratedLoopSpace d).basepoint :=
  isEilenbergMacLaneSpace_iff_of_subsingleton.mpr ⟨h.pathConnectedSpace_iteratedLoopSpace_of_lt hnd,
    fun k _ ↦ h.subsingleton_homotopyGroup_iteratedLoopSpace_of_lt hnd k⟩

/-- Over-looping $K(1, m)$ property (`GenLoop`) when $(X, x)$ is $K(G, n)$ and $n < d$. -/
theorem IsEilenbergMacLaneSpace.isEilenbergMacLaneSpace_punit_genLoopSpace_of_lt [NeZero n]
    (h : IsEilenbergMacLaneSpace G n X x) {d : ℕ} (hnd : n < d) (m : ℕ) [NeZero m] :
    IsEilenbergMacLaneSpace PUnit.{w + 1} m (Ω^ (Fin d) X x) _root_.GenLoop.const :=
  isEilenbergMacLaneSpace_iff_of_subsingleton.mpr ⟨h.pathConnectedSpace_genLoopSpace_of_lt hnd,
    fun k _ ↦ h.subsingleton_homotopyGroup_genLoopSpace_of_lt hnd k⟩
end IteratedLoopDelooping

/-! ### 5. Serre fibration delooping, same-degree extensions, and separated-degree obstructions -/

namespace TopCat
section FibrationDelooping
variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B}

/-- Boundary isomorphism $\pi_{k+2}(B, b) \simeq^* \pi_{k+1}(p^{-1}(b), e)$ ($\pi_k(E) = 1$). -/
def fibrationBoundaryMulEquiv (hp : serreFibrations p) (e : p.fiber b)
    (hE : ∀ k ≠ 0, Subsingleton (π_ k E e.1)) (k : ℕ) :
    π_ (k + 2) B b ≃* π_ (k + 1) (p.fiber b) e := by
  have : Subsingleton (π_ (k + 1) E e.1) := hE (k + 1) (Nat.succ_ne_zero k)
  have : Subsingleton (HomotopyGroup (Option (Fin (k + 1))) E e.1) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv (k + 1)).symm).subsingleton_congr.mpr
      (hE (k + 2) (Nat.succ_ne_zero _))
  refine (HomotopyGroup.congrMulEquiv (finSuccEquiv (k + 1))).trans
    (MulEquiv.ofBijective (fibrationBoundaryHom (N := Fin (k + 1)) hp e) ⟨?_, ?_⟩)
  · refine (injective_iff_map_eq_one _).mpr fun a ha ↦ ?_
    rw [coe_fibrationBoundaryHom, ← HomotopyGroup.mk_const_eq_one] at ha
    exact ((fibrationBoundary_eq_const_iff_of_subsingleton (e := e) hp).mp ha).trans
      HomotopyGroup.mk_const_eq_one
  · rw [coe_fibrationBoundaryHom]
    exact surjective_fibrationBoundary_of_subsingleton (N := Fin (k + 1)) (e := e) hp

/-- Definitional expansion of `TopCat.fibrationBoundaryMulEquiv`. -/
theorem fibrationBoundaryMulEquiv_def (hp : serreFibrations p) (e : p.fiber b)
    (hE : ∀ k ≠ 0, Subsingleton (π_ k E e.1)) (k : ℕ) :
    (fibrationBoundaryMulEquiv hp e hE k).toMonoidHom =
      (fibrationBoundaryHom (N := Fin (k + 1)) hp e).comp
        (HomotopyGroup.congrMulEquiv (finSuccEquiv (k + 1))).toMonoidHom := (rfl)

/-- Action of `fibrationBoundaryMulEquiv` via the Serre fibration boundary map. -/
@[simp, grind =] theorem fibrationBoundaryMulEquiv_apply (hp : serreFibrations p) (e : p.fiber b)
    (hE : ∀ k ≠ 0, Subsingleton (π_ k E e.1)) (k : ℕ) (a : π_ (k + 2) B b) :
    fibrationBoundaryMulEquiv hp e hE k a =
      fibrationBoundary hp e (HomotopyGroup.congrEquiv (finSuccEquiv (k + 1)) a) := by
  change (fibrationBoundaryMulEquiv hp e hE k).toMonoidHom a = _
  rw [fibrationBoundaryMulEquiv_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_fibrationBoundaryHom, HomotopyGroup.congrMulEquiv_apply]

/-- $p^{-1}(b)$ is path-connected when $E$ is path-connected and $(B, b)$ is $K(G, n + 1)$. -/
theorem pathConnectedSpace_fiber_of_isEilenbergMacLaneSpace_base {G : Type v} [Group G] {n : ℕ}
    [NeZero n] (hp : serreFibrations p) [PathConnectedSpace E] (e : p.fiber b)
    (hB : IsEilenbergMacLaneSpace G (n + 1) B b) : PathConnectedSpace (p.fiber b) := by
  refine PathConnectedSpace.mk ⟨e⟩ fun x y ↦ ?_
  have hsub : Subsingleton (HomotopyGroup (Option (Fin 0)) B b) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv 0).symm).subsingleton_congr.mpr
      (hB.subsingleton_homotopyGroup (by have := NeZero.ne n; omega))
  have join_e (z : p.fiber b) : Joined e z := by
    obtain ⟨c, hc⟩ := (joined_iff_mem_range_fibrationBoundary hp z).mp
      (PathConnectedSpace.joined e.1 z.1)
    rw [hsub.elim c ⟦_root_.GenLoop.const⟧, fibrationBoundary_const] at hc
    have h1 := HomotopyGroup.mk_eq_mk_iff_joined.mp hc
    rwa [GenLoop.const_apply, genLoopHomeoOfIsEmpty_symm_apply] at h1
  exact (join_e x).symm.trans (join_e y)

/-- Fibration delooping (base to fiber) when $E$ is weakly contractible ($n \ge 1$). -/
theorem isEilenbergMacLaneSpace_fiber_of_base {G : Type v} [Group G] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) [PathConnectedSpace E] (e : p.fiber b)
    (hE : ∀ k ≠ 0, Subsingleton (π_ k E e.1))
    (hB : IsEilenbergMacLaneSpace G (n + 1) B b) : IsEilenbergMacLaneSpace G n (p.fiber b) e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  refine .mk (pathConnectedSpace_fiber_of_isEilenbergMacLaneSpace_base hp e hB) (fun k hk0 hkn ↦ ?_)
    (hB.nonempty_homotopyGroupMulEquiv.map (fibrationBoundaryMulEquiv hp e hE m).symm.trans)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
  exact (fibrationBoundaryMulEquiv hp e hE r).toEquiv.subsingleton_congr.mp
    (hB.subsingleton_homotopyGroup (by omega))

/-- Fibration delooping (fiber to base) when $\pi_k(E) = 1$ ($k \ne 0$) and $\pi_1(B, b) = 1$. -/
theorem isEilenbergMacLaneSpace_base_of_fiber {G : Type v} [Group G] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) (e : p.fiber b) (hE : ∀ k ≠ 0, Subsingleton (π_ k E e.1))
    [PathConnectedSpace B] (hB₁ : Subsingleton (π_ 1 B b))
    (hF : IsEilenbergMacLaneSpace G n (p.fiber b) e) :
    IsEilenbergMacLaneSpace G (n + 1) B b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  refine .mk inferInstance (fun k hk0 hkn ↦ ?_)
    (hF.nonempty_homotopyGroupMulEquiv.map (fibrationBoundaryMulEquiv hp e hE m).trans)
  rcases k with _ | _ | r
  exacts [absurd rfl hk0, hB₁, (fibrationBoundaryMulEquiv hp e hE r).toEquiv.subsingleton_congr.mpr
    (hF.subsingleton_homotopyGroup (by omega))]

/-- Simply connected Serre fibration delooping equivalence when $E$ is weakly contractible. -/
theorem isEilenbergMacLaneSpace_base_iff_fiber {G : Type v} [Group G] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) [PathConnectedSpace E] [SimplyConnectedSpace B] (e : p.fiber b)
    (hE : ∀ k ≠ 0, Subsingleton (π_ k E e.1)) :
    IsEilenbergMacLaneSpace G (n + 1) B b ↔ IsEilenbergMacLaneSpace G n (p.fiber b) e :=
  ⟨isEilenbergMacLaneSpace_fiber_of_base hp e hE,
   isEilenbergMacLaneSpace_base_of_fiber hp e hE
     (HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mpr inferInstance)⟩
end FibrationDelooping

section SameDegreeExtension
variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B}

/-- Path-connectedness of $E$ when $B$ and $p^{-1}(b)$ (containing $e$) are path-connected. -/
theorem pathConnectedSpace_total_of_pathConnectedSpace (hp : serreFibrations p) (e : p.fiber b)
    [PathConnectedSpace (p.fiber b)] [PathConnectedSpace B] : PathConnectedSpace E := by
  obtain ⟨x₀, hx₀⟩ := e; obtain rfl : p x₀ = b := Set.mem_singleton_iff.mp hx₀
  exact PathConnectedSpace.mk ⟨x₀⟩ fun x y ↦
    (joined_of_mem_serreFibrations hp (PathConnectedSpace.joined (p x) (p x₀))).trans
      (joined_of_mem_serreFibrations hp (PathConnectedSpace.joined (p y) (p x₀))).symm

private theorem subsingleton_total_of_subsingleton_fiber_base (hp : serreFibrations p)
    (e : p.fiber b) {k : ℕ} [NeZero k] (hF : Subsingleton (π_ k (p.fiber b) e))
    (hB : Subsingleton (π_ k B b)) : Subsingleton (π_ k E e.1) :=
  subsingleton_iff_forall_eq 1 |>.mpr fun α ↦ by
    obtain ⟨β, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp).mpr
      (hB.elim (HomotopyGroup.map p.hom (Set.mem_singleton_iff.mp e.2) α) ⟦_root_.GenLoop.const⟧)
    rw [hF.elim β 1, HomotopyGroup.map_one]

private theorem surjective_proj_succ_of_subsingleton_fiber (hp : serreFibrations p) (e : p.fiber b)
    {r : ℕ} [Subsingleton (π_ r (p.fiber b) e)] : Function.Surjective
      (HomotopyGroup.map (N := Fin (r + 1)) p.hom (Set.mem_singleton_iff.mp e.2)) := fun c ↦ by
  obtain ⟨a, ha⟩ := surjective_homotopyGroupMap_of_subsingleton hp (e := e)
    ((HomotopyGroup.congrEquiv (finSuccEquiv r).symm).symm c)
  exact ⟨HomotopyGroup.congrEquiv (finSuccEquiv r).symm a,
    (HomotopyGroup.map_congrEquiv _ _ _ a).trans ((Equiv.eq_symm_apply _).mp ha)⟩

/-- Same-degree Serre fibration recognition: $(E, e)$ is $K(\pi_n(E, e), n)$ ($n \ge 1$). -/
theorem isEilenbergMacLaneSpace_total_of_same_degree {G₁ : Type v} {G₂ : Type w}
    [Group G₁] [Group G₂] {n : ℕ} [NeZero n] (hp : serreFibrations p) (e : p.fiber b)
    (hF : IsEilenbergMacLaneSpace G₁ n (p.fiber b) e)
    (hB : IsEilenbergMacLaneSpace G₂ n B b) : IsEilenbergMacLaneSpace (π_ n E e.1) n E e.1 := by
  have := hF.pathConnectedSpace; have := hB.pathConnectedSpace
  refine isEilenbergMacLaneSpace_homotopyGroup_iff.mpr
    ⟨pathConnectedSpace_total_of_pathConnectedSpace hp e, fun k hk0 hkn ↦ ?_⟩
  have : NeZero k := ⟨hk0⟩
  exact subsingleton_total_of_subsingleton_fiber_base hp e
    (hF.subsingleton_homotopyGroup hkn) (hB.subsingleton_homotopyGroup hkn)

/-- If $(p^{-1}(b), e)$ and $(B, b)$ are both aspherical, then $(E, e)$ is aspherical. -/
theorem isAspherical_total_of_isAspherical (hp : serreFibrations p) (e : p.fiber b)
    (hF : IsAspherical (p.fiber b) e) (hB : IsAspherical B b) : IsAspherical E e.1 :=
  (isEilenbergMacLaneSpace_one_iff.mp (isEilenbergMacLaneSpace_total_of_same_degree hp e
    (isEilenbergMacLaneSpace_one_iff.mpr hF.isEilenbergMacLaneSpaceOne_fundamentalGroup)
    (isEilenbergMacLaneSpace_one_iff.mpr
      hB.isEilenbergMacLaneSpaceOne_fundamentalGroup))).isAspherical

/-- $i_* \colon \pi_n(p^{-1}(b), e) \to* \pi_n(E, e)$ is injective when $(B, b)$ is $K(G_2, n)$. -/
theorem injective_fiberι_of_same_degree {G₂ : Type w} [Group G₂] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) (e : p.fiber b) (hB : IsEilenbergMacLaneSpace G₂ n B b) :
    Function.Injective (HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)) := by
  have hsub : Subsingleton (HomotopyGroup (Option (Fin n)) B b) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv n).symm).subsingleton_congr.mpr
      (hB.subsingleton_homotopyGroup (Nat.ne_of_gt (Nat.lt_succ_self n)))
  refine (injective_iff_map_eq_one _).mpr fun a ha ↦ ?_
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at ha
  obtain ⟨c, rfl⟩ := (mem_range_fibrationBoundary_iff hp).mpr ha
  rw [hsub.elim c ⟦_root_.GenLoop.const⟧, fibrationBoundary_const, HomotopyGroup.mk_const_eq_one]

/-- $p_* \colon \pi_n(E, e) \to* \pi_n(B, b)$ is surjective when $(p^{-1}(b), e)$ is $K(G_1, n)$. -/
theorem surjective_proj_of_same_degree {G₁ : Type v} [Group G₁] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) (e : p.fiber b) (hF : IsEilenbergMacLaneSpace G₁ n (p.fiber b) e) :
    Function.Surjective (HomotopyGroup.mapHom (N := Fin n) p.hom
      (Set.mem_singleton_iff.mp e.2)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have := hF.subsingleton_homotopyGroup (Nat.ne_of_lt (Nat.lt_succ_self r))
  exact surjective_proj_succ_of_subsingleton_fiber hp e

/-- Exactness $\mathrm{im}(i_*) = \ker(p_*)$ in degree $n \ge 1$ for any Serre fibration. -/
theorem range_fiberι_eq_ker_proj {n : ℕ} [NeZero n] (hp : serreFibrations p) (e : p.fiber b) :
    (HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
        (_root_.TopCat.Hom.fiberι_apply p b e)).range =
      (HomotopyGroup.mapHom (N := Fin n) p.hom (Set.mem_singleton_iff.mp e.2)).ker := by
  ext α; simp only [MonoidHom.mem_range, MonoidHom.mem_ker, HomotopyGroup.mapHom_apply,
    ← HomotopyGroup.mk_const_eq_one]
  exact mem_range_homotopyGroupMap_fiberι_iff hp

/-- Normality of $\mathrm{im}(i_*) \le \pi_n(E, e)$ ($n \ge 1$) for a Serre fibration. -/
theorem normal_range_fiberι {n : ℕ} [NeZero n] (hp : serreFibrations p) (e : p.fiber b) :
    (HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)).range.Normal := by
  rw [range_fiberι_eq_ker_proj hp e]; infer_instance

/-- Quotient isomorphism $\pi_n(E, e) / \mathrm{im}(i_*) \simeq^* \pi_n(B, b)$ ($n \ge 1$). -/
def sameDegreeQuotientMulEquiv {G₁ : Type v} [Group G₁] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) (e : p.fiber b) (hF : IsEilenbergMacLaneSpace G₁ n (p.fiber b) e)
    [(HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)).range.Normal] :
    (π_ n E e.1) ⧸ (HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)).range ≃* π_ n B b :=
  (QuotientGroup.quotientMulEquivOfEq (range_fiberι_eq_ker_proj hp e)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_proj_of_same_degree hp e hF))

/-- Definitional expansion of `TopCat.sameDegreeQuotientMulEquiv`. -/
theorem sameDegreeQuotientMulEquiv_def {G₁ : Type v} [Group G₁] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) (e : p.fiber b) (hF : IsEilenbergMacLaneSpace G₁ n (p.fiber b) e)
    [(HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)).range.Normal] : sameDegreeQuotientMulEquiv hp e hF =
      (QuotientGroup.quotientMulEquivOfEq (range_fiberι_eq_ker_proj hp e)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_proj_of_same_degree hp e hF)) := by
  rfl

/-- Action of `sameDegreeQuotientMulEquiv` on a coset in $\pi_n(E, e) / \mathrm{im}(i_*)$. -/
@[simp, grind =] theorem sameDegreeQuotientMulEquiv_mk {G₁ : Type v} [Group G₁] {n : ℕ} [NeZero n]
    (hp : serreFibrations p) (e : p.fiber b) (hF : IsEilenbergMacLaneSpace G₁ n (p.fiber b) e)
    [(HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)).range.Normal] (α : π_ n E e.1) :
    sameDegreeQuotientMulEquiv hp e hF (QuotientGroup.mk α) =
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.mp e.2) α := (rfl)

/-- Split product $\pi_n(E, e) \simeq^* \pi_n(p^{-1}(b), e) \times \pi_n(B, b)$ ($n \ge 2$). -/
def splitFibrationHomotopyGroupMulEquiv {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hp : serreFibrations p) {e : p.fiber b} {s : B ⟶ E}
    (hs : s ≫ p = 𝟙 B) (hsb : s b = e.1) : π_ n E e.1 ≃* π_ n (p.fiber b) e × π_ n B b := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let iHom := HomotopyGroup.mapHom (N := Fin n) (p.fiberι b).hom
    (_root_.TopCat.Hom.fiberι_apply p b e)
  let pHom := HomotopyGroup.mapHom (N := Fin n) p.hom (Set.mem_singleton_iff.mp e.2)
  let sHom := HomotopyGroup.mapHom (N := Fin n) s.hom hsb
  have hps_apply (v : π_ n B b) : pHom (sHom v) = v := HomotopyGroup.map_map_of_comp_eq_id
    p.hom s.hom hsb (Set.mem_singleton_iff.mp e.2) (congrArg _root_.TopCat.Hom.hom hs) v
  have hpi_apply (u : π_ n (p.fiber b) e) : pHom (iHom u) = 1 :=
    ((mem_range_homotopyGroupMap_fiberι_iff hp).mp ⟨u, rfl⟩).trans HomotopyGroup.mk_const_eq_one
  let ψ : π_ n (p.fiber b) e × π_ n B b →* π_ n E e.1 :=
    { toFun uv := iHom uv.1 * sHom uv.2, map_one' := by simp
      map_mul' _ _ := by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; exact mul_mul_mul_comm .. }
  refine (MulEquiv.ofBijective ψ ⟨(injective_iff_map_eq_one ψ).mpr fun ⟨u, v⟩ huv ↦ ?_,
    fun w ↦ ?_⟩).symm
  · obtain rfl : v = 1 := by
      simpa only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_one, hpi_apply, hps_apply,
        one_mul] using congrArg pHom huv
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one] at huv
    exact Prod.ext ((injective_iff_map_eq_one iHom).mp
      (injective_homotopyGroupMap_fiberι_of_section hp hs hsb) u huv) rfl
  · have hw : pHom (w * (sHom (pHom w))⁻¹) = 1 := by
      rw [map_mul, map_inv, hps_apply, mul_inv_cancel]
    obtain ⟨u, hu⟩ := (mem_range_homotopyGroupMap_fiberι_iff hp).mpr
      (hw.trans HomotopyGroup.mk_const_eq_one.symm)
    refine ⟨(u, pHom w), ?_⟩
    change iHom u * sHom (pHom w) = w; change iHom u = _ at hu; rw [hu, inv_mul_cancel_right]

/-- Definitional inverse formula for `TopCat.splitFibrationHomotopyGroupMulEquiv`. -/
theorem splitFibrationHomotopyGroupMulEquiv_def {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hp : serreFibrations p) {e : p.fiber b} {s : B ⟶ E} (hs : s ≫ p = 𝟙 B) (hsb : s b = e.1)
    (uv : π_ n (p.fiber b) e × π_ n B b) :
    (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb).symm uv =
      HomotopyGroup.map (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e) uv.1 *
        HomotopyGroup.map s.hom hsb uv.2 := (rfl)

/-- Action of the inverse of `splitFibrationHomotopyGroupMulEquiv` on a pair $(u, v)$. -/
@[simp, grind =] theorem splitFibrationHomotopyGroupMulEquiv_symm_apply {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hp : serreFibrations p) {e : p.fiber b} {s : B ⟶ E} (hs : s ≫ p = 𝟙 B)
    (hsb : s b = e.1) (u : π_ n (p.fiber b) e) (v : π_ n B b) :
    (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb).symm (u, v) =
      HomotopyGroup.map (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e) u *
        HomotopyGroup.map s.hom hsb v := (rfl)

/-- Second coordinate of `splitFibrationHomotopyGroupMulEquiv` is induced by $p$. -/
@[simp, grind =] theorem snd_splitFibrationHomotopyGroupMulEquiv_apply {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hp : serreFibrations p) {e : p.fiber b} {s : B ⟶ E} (hs : s ≫ p = 𝟙 B)
    (hsb : s b = e.1) (w : π_ n E e.1) :
    (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb w).2 =
      HomotopyGroup.map p.hom (Set.mem_singleton_iff.mp e.2) w := by
  set uv := splitFibrationHomotopyGroupMulEquiv hn hp hs hsb w
  rw [← (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb).symm_apply_apply w,
    splitFibrationHomotopyGroupMulEquiv_def, HomotopyGroup.map_mul]
  have hpi : HomotopyGroup.map p.hom (Set.mem_singleton_iff.mp e.2)
      (HomotopyGroup.map (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e) uv.1) = 1 :=
    ((mem_range_homotopyGroupMap_fiberι_iff hp).mp ⟨uv.1, rfl⟩).trans HomotopyGroup.mk_const_eq_one
  rw [hpi, one_mul, HomotopyGroup.map_map_of_comp_eq_id p.hom s.hom hsb _
    (congrArg _root_.TopCat.Hom.hom hs) uv.2]

/-- Image under $i_*$ of the first coordinate of `splitFibrationHomotopyGroupMulEquiv`. -/
@[simp, grind =] theorem mapHom_fiberι_fst_splitFibrationHomotopyGroupMulEquiv_apply {n : ℕ}
    [NeZero n] (hn : 2 ≤ n) (hp : serreFibrations p) {e : p.fiber b} {s : B ⟶ E}
    (hs : s ≫ p = 𝟙 B) (hsb : s b = e.1) (w : π_ n E e.1) :
    HomotopyGroup.map (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e)
        (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb w).1 =
      w * (HomotopyGroup.map s.hom hsb
        (HomotopyGroup.map p.hom (Set.mem_singleton_iff.mp e.2) w))⁻¹ := by
  have hsymm := (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb).symm_apply_apply w
  rw [← Prod.eta (splitFibrationHomotopyGroupMulEquiv hn hp hs hsb w),
    splitFibrationHomotopyGroupMulEquiv_symm_apply,
    snd_splitFibrationHomotopyGroupMulEquiv_apply] at hsymm
  exact eq_mul_inv_of_mul_eq hsymm

/-- Split Serre fibration product theorem: $(E, e)$ is $K(G_1 \times G_2, n)$ for $n \ge 2$. -/
theorem isEilenbergMacLaneSpace_prod_of_section {G₁ : Type v} {G₂ : Type w}
    [Group G₁] [Group G₂] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hp : serreFibrations p) {e : p.fiber b}
    {s : B ⟶ E} (hs : s ≫ p = 𝟙 B) (hsb : s b = e.1)
    (hF : IsEilenbergMacLaneSpace G₁ n (p.fiber b) e)
    (hB : IsEilenbergMacLaneSpace G₂ n B b) : IsEilenbergMacLaneSpace (G₁ × G₂) n E e.1 :=
  hF.nonempty_homotopyGroupMulEquiv.elim fun e₁ ↦ hB.nonempty_homotopyGroupMulEquiv.elim fun e₂ ↦
    (isEilenbergMacLaneSpace_total_of_same_degree hp e hF hB).of_mulEquiv
      ((splitFibrationHomotopyGroupMulEquiv hn hp hs hsb).trans (e₁.prodCongr e₂))
end SameDegreeExtension

section SeparatedDegreeObstruction
variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B}

/-- Bijectivity of $i_* \colon \pi_m(p^{-1}(b), e) \to \pi_m(E, e)$ under $m + 1 < n \lor n < m$. -/
theorem bijective_fiberι_of_separated_degrees {G₂ : Type w} [Group G₂] {m n : ℕ}
    [NeZero m] [NeZero n] (hsep : m + 1 < n ∨ n < m)
    (hp : serreFibrations p) (e : p.fiber b) (hB : IsEilenbergMacLaneSpace G₂ n B b) :
    Function.Bijective (HomotopyGroup.map (N := Fin m) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne m)
  exact bijective_homotopyGroupMap_fiberι_of_mem_serreFibrations hp
    (hB.subsingleton_homotopyGroup (by omega)) (hB.subsingleton_homotopyGroup (by omega)) e

/-- Bijectivity of $p_* \colon \pi_n(E, e) \to \pi_n(B, b)$ under $m + 1 < n \lor n < m$. -/
theorem bijective_proj_of_separated_degrees {G₁ : Type v} [Group G₁] {m n : ℕ}
    [NeZero m] [NeZero n] (hsep : m + 1 < n ∨ n < m)
    (hp : serreFibrations p) (e : p.fiber b) (hF : IsEilenbergMacLaneSpace G₁ m (p.fiber b) e) :
    Function.Bijective (HomotopyGroup.map (N := Fin n) p.hom
      (Set.mem_singleton_iff.mp e.2)) := by
  have : Subsingleton (π_ n (p.fiber b) e) := hF.subsingleton_homotopyGroup (by omega)
  refine ⟨injective_homotopyGroupMap_of_subsingleton hp, ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have : Subsingleton (π_ r (p.fiber b) e) := hF.subsingleton_homotopyGroup (by omega)
  exact surjective_proj_succ_of_subsingleton_fiber hp e

/-- $\pi_k(E, e) = 1$ for $k \notin \{0, m, n\}$ with $K(G_1, m)$ fiber and $K(G_2, n)$ base. -/
theorem subsingleton_homotopyGroup_total_of_separated_degrees {G₁ : Type v} {G₂ : Type w}
    [Group G₁] [Group G₂] {m n : ℕ} [NeZero m] [NeZero n] (hp : serreFibrations p) (e : p.fiber b)
    (hF : IsEilenbergMacLaneSpace G₁ m (p.fiber b) e) (hB : IsEilenbergMacLaneSpace G₂ n B b)
    {k : ℕ} (hk0 : k ≠ 0) (hkm : k ≠ m) (hkn : k ≠ n) : Subsingleton (π_ k E e.1) :=
  have : NeZero k := ⟨hk0⟩
  subsingleton_total_of_subsingleton_fiber_base hp e
    (hF.subsingleton_homotopyGroup hkm) (hB.subsingleton_homotopyGroup hkn)

/-- If $m + 1 < n \lor n < m$, $E$ is path-connected, $\pi_m(E) \cong G_1$, $\pi_n(E) \cong G_2$. -/
theorem nonempty_homotopyGroup_total_mulEquiv_of_separated_degrees {G₁ : Type v} {G₂ : Type w}
    [Group G₁] [Group G₂] {m n : ℕ} [NeZero m] [NeZero n] (hsep : m + 1 < n ∨ n < m)
    (hp : serreFibrations p) (e : p.fiber b) (hF : IsEilenbergMacLaneSpace G₁ m (p.fiber b) e)
    (hB : IsEilenbergMacLaneSpace G₂ n B b) :
    PathConnectedSpace E ∧ Nonempty (π_ m E e.1 ≃* G₁) ∧ Nonempty (π_ n E e.1 ≃* G₂) := by
  have := hF.pathConnectedSpace; have := hB.pathConnectedSpace
  exact ⟨pathConnectedSpace_total_of_pathConnectedSpace hp e,
    hF.nonempty_homotopyGroupMulEquiv.map (MulEquiv.ofBijective
      (HomotopyGroup.mapHom (N := Fin m) (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e))
      (bijective_fiberι_of_separated_degrees hsep hp e hB)).symm.trans,
    hB.nonempty_homotopyGroupMulEquiv.map (MulEquiv.ofBijective
      (HomotopyGroup.mapHom (N := Fin n) p.hom (Set.mem_singleton_iff.mp e.2))
      (bijective_proj_of_separated_degrees hsep hp e hF)).trans⟩

/-- Separated-degree obstruction: $(E, e)$ is never $K(H, k)$ ($k \ge 1$) for nontrivial $G_i$. -/
theorem not_isEilenbergMacLaneSpace_total_of_separated_degrees {G₁ : Type v} {G₂ : Type w}
    [Group G₁] [Group G₂] [Nontrivial G₁] [Nontrivial G₂] {m n : ℕ} [NeZero m] [NeZero n]
    (hsep : m + 1 < n ∨ n < m) (hp : serreFibrations p) (e : p.fiber b)
    (hF : IsEilenbergMacLaneSpace G₁ m (p.fiber b) e) (hB : IsEilenbergMacLaneSpace G₂ n B b)
    (H : Type w') [Group H] (k : ℕ) [NeZero k] : ¬ IsEilenbergMacLaneSpace H k E e.1 := fun hE ↦ by
  obtain ⟨-, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    nonempty_homotopyGroup_total_mulEquiv_of_separated_degrees hsep hp e hF hB
  rcases eq_or_ne k m with rfl | hkm
  · exact not_subsingleton G₂
      (e₂.toEquiv.subsingleton_congr.mp (hE.subsingleton_homotopyGroup (by omega)))
  · exact not_subsingleton G₁
      (e₁.toEquiv.subsingleton_congr.mp (hE.subsingleton_homotopyGroup hkm.symm))
end SeparatedDegreeObstruction
end TopCat

/-! ### 6. Concrete `[Nontrivial]` positive and negative witnesses -/

section ConcreteWitnesses
/-- $\mathbb{R}/\mathbb{Z}$ (`AddCircle (1 : ℝ)`) is of type $K(\mathbb{Z}, 1)$. -/
theorem isEilenbergMacLaneSpace_addCircle_one (x : AddCircle (1 : ℝ)) :
    IsEilenbergMacLaneSpace (Multiplicative ℤ) 1 (AddCircle (1 : ℝ)) x :=
  isEilenbergMacLaneSpace_one_iff.mpr (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero x)

/-- Critical loop witness: $\pi_0(\Omega^{[1]}(\mathbb{R}/\mathbb{Z}, 0)) \simeq \mathbb{Z}$. -/
theorem nonempty_zerothHomotopy_loopSpace_addCircle_one_equiv_int :
    Nonempty (ZerothHomotopy
      ((BasedTopologicalSpace.mk (AddCircle (1 : ℝ)) 0).iteratedLoopSpace 1).carrier ≃ ℤ) :=
  (isEilenbergMacLaneSpace_addCircle_one 0).nonempty_zerothHomotopy_iteratedLoopSpace_equiv.map
    fun e ↦ e.trans Multiplicative.toAdd

/-- Over-looped witness: $\pi_m(\Omega^{[2]}(\mathbb{R}/\mathbb{Z}, 0)) = 1$ for all $m \ge 0$. -/
theorem subsingleton_homotopyGroup_doubleLoopSpace_addCircle_one (m : ℕ) :
    Subsingleton (π_ m
      ((BasedTopologicalSpace.mk (AddCircle (1 : ℝ)) 0).iteratedLoopSpace 2).carrier
      ((BasedTopologicalSpace.mk (AddCircle (1 : ℝ)) 0).iteratedLoopSpace 2).basepoint) :=
  (isEilenbergMacLaneSpace_addCircle_one 0).subsingleton_homotopyGroup_iteratedLoopSpace_of_lt
    Nat.one_lt_two m

/-- Over-looped $K(1, m)$ witness on $\Omega^{[2]}(\mathbb{R}/\mathbb{Z}, 0)$ for $m \ge 1$. -/
theorem isEilenbergMacLaneSpace_punit_doubleLoopSpace_addCircle_one (m : ℕ) [NeZero m] :
    IsEilenbergMacLaneSpace PUnit.{1} m
      ((BasedTopologicalSpace.mk (AddCircle (1 : ℝ)) 0).iteratedLoopSpace 2).carrier
      ((BasedTopologicalSpace.mk (AddCircle (1 : ℝ)) 0).iteratedLoopSpace 2).basepoint :=
  (isEilenbergMacLaneSpace_addCircle_one 0).isEilenbergMacLaneSpace_punit_iteratedLoopSpace_of_lt
    Nat.one_lt_two m

/-- Positive degree-$1$ non-abelian witness: the bouquet of two circles realizes $K(F_2, 1)$. -/
theorem isEilenbergMacLaneSpace_wedgeSum_circle_fin_two :
    IsEilenbergMacLaneSpace (FreeGroup (Fin 2)) 1
      (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) (WedgeSum.base fun _ : Fin 2 ↦ (1 : Circle)) :=
  isEilenbergMacLaneSpace_one_iff.mpr (WedgeSum.isEilenbergMacLaneSpaceOne_circle (Fin 2))

/-- The two canonical generators of `FreeGroup (Fin 2)` do not commute. -/
theorem freeGroup_fin_two_mul_ne :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := fun h ↦ by
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hφ := congrArg (fun g ↦ φ g 0) h
  simp only [φ, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply] at hφ; revert hφ; decide

/-- Negative higher-degree witness for $F_2$: no $(X, x)$ is $K(F_2, n)$ for $n \ge 2$. -/
theorem not_isEilenbergMacLaneSpace_freeGroup_fin_two {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (X : Type u) [TopologicalSpace X] (x : X) :
    ¬ IsEilenbergMacLaneSpace (FreeGroup (Fin 2)) n X x :=
  not_isEilenbergMacLaneSpace_of_mul_ne freeGroup_fin_two_mul_ne hn X x

/-- Negative product witness on $S^1 \times S^2$: not $K(H, k)$ for any $H$ and $k \ge 1$. -/
theorem not_isEilenbergMacLaneSpace_addCircle_prod_sphere_two (H : Type u) [Group H] (k : ℕ)
    [NeZero k] (z : AddCircle (1 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsEilenbergMacLaneSpace H k
      (AddCircle (1 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) z := by
  intro h; rcases eq_or_ne k 1 with rfl | hk1
  · have hprod2 := (HomotopyGroup.prodEquiv (N := Fin 2) z.1 z.2).subsingleton_congr.mp
      (h.subsingleton_homotopyGroup (by decide))
    obtain ⟨a, b, hab⟩ :=
      nontrivial_homotopyGroup_sphere (n := 0) (E := EuclideanSpace ℝ (Fin 3)) (by simp) z.2
    exact hab (congrArg Prod.snd (@Subsingleton.elim _ hprod2 (1, a) (1, b)))
  · have hprod1 := (HomotopyGroup.prodEquiv (N := Fin 1) z.1 z.2).subsingleton_congr.mp
      (h.subsingleton_homotopyGroup hk1.symm)
    obtain ⟨e1⟩ := (isEilenbergMacLaneSpace_addCircle_one z.1).nonempty_homotopyGroupMulEquiv
    obtain ⟨a, b, hab⟩ := e1.toEquiv.nontrivial
    exact hab (congrArg Prod.fst (@Subsingleton.elim _ hprod1 (a, 1) (b, 1)))
end ConcreteWitnesses
end TauCeti
end
