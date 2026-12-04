/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ConeCofibration
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.SingularHomology.WedgeSum
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Homotopy.Extension.Sphere

/-!
# Sphere Smash Homeomorphism, Cross-Product Law, and General Moore Fundamental Classes

Following A. Hatcher (*Algebraic Topology*, §§2.2, 3.B) and J. A. Neisendorfer (*Algebraic Methods
in Unstable Homotopy Theory*, Ch. 1–2), this module proves under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems, `0` `import all`):

1. **Sphere Smash Homeomorphism `S^{p+1} ∧ S^{q+1} ≃ₜ S^{p+q+2}`**:
   constructs `sphereSmashMap p q : C(S^{p+1} × S^{q+1}, S^{p+q+2})` and
   `sphereSmashHomeo p q : S^{p+1} ∧ S^{q+1} ≃ₜ S^{p+q+2}`.
2. **Top Integral Homology Isomorphism & Cross-Product Sign Law**:
   via punctured-cube radial deformation retraction onto `S^{p+1} ∨ S^{q+1}`, excision, and the
   Künneth isomorphism, proves `isIso_singularHomology_sphereSmashMap`,
   `sphereSmashMap_cross_eq_sign_smul`, and defines `sphereSmashSign p q ∈ {1, -1}` satisfying
   `(sphereSmashMap p q)_* ([S^{p+1}] × [S^{q+1}]) = sphereSmashSign p q • [S^{p+q+2}]`.
3. **General Coefficient Cross-Product Reduction & Uniform Moore Fundamental Class**:
   reduces the cross-product fundamental-class law to any coefficient pairing
   `q : ℤ → M`, `μ : M ⊗ M → M` with `(λ_ ℤ).hom ≫ q = (q ⊗ₘ q) ≫ μ`
   (`sphereSmashMap_coeffCross_eq_sign_smul`), and defines the uniform Moore fundamental class
   `mooreFundClassGenCoeff M q k d hdM ∈ H_{k+2}(MooreCone k d; M)` for every `k : ℕ` (including
   `k = 0`, `MC 0 d = P²(d)`).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits MonoidalCategory
  Function Metric Set Topology Topology.Homotopy TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ConeCofibration
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open scoped TensorProduct Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereSmashCross

private abbrev singH (M : ModuleCat.{0} ℤ) (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

/-! ### 1. Sphere Smash Quotient Map and Homeomorphism -/

section SphereSmashHomeomorphism

private def finAppendCube (p q : ℕ) : C((I^(Fin p)) × (I^(Fin q)), I^(Fin (p + q))) :=
  ⟨fun z i ↦ Fin.addCases z.1 z.2 i, continuous_pi fun i ↦ by
    by_cases h : i.1 < p
    · let j : Fin p := ⟨i.1, h⟩
      have hi : i = Fin.castAdd q j := Fin.ext rfl
      have hfun : (fun z : (I^(Fin p)) × (I^(Fin q)) ↦ Fin.addCases z.1 z.2 i) =
          fun z ↦ z.1 j := funext fun z ↦ by
        rw [hi, Fin.addCases_left]
      rw [hfun]
      exact (continuous_apply j).comp continuous_fst
    · let j : Fin q := ⟨i.1 - p, by omega⟩
      have hi : i = Fin.natAdd p j := Fin.ext (by
        simp only [Fin.val_natAdd, j]
        omega)
      have hfun : (fun z : (I^(Fin p)) × (I^(Fin q)) ↦ Fin.addCases z.1 z.2 i) =
          fun z ↦ z.2 j := funext fun z ↦ by
        rw [hi, Fin.addCases_right]
      rw [hfun]
      exact (continuous_apply j).comp continuous_snd⟩

private lemma finAppendCube_mem_boundary_iff (p q : ℕ) (x : I^(Fin p)) (y : I^(Fin q)) :
    finAppendCube p q (x, y) ∈ Cube.boundary (Fin (p + q)) ↔
      x ∈ Cube.boundary (Fin p) ∨ y ∈ Cube.boundary (Fin q) := by
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (motive := fun k ↦ (finAppendCube p q (x, y) k = 0 ∨
        finAppendCube p q (x, y) k = 1) → _)
      (fun j hj ↦ Or.inl ⟨j, by simpa [finAppendCube] using hj⟩)
      (fun j hj ↦ Or.inr ⟨j, by simpa [finAppendCube] using hj⟩) i hi
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd q j, by simpa [finAppendCube] using hj⟩
    · exact ⟨Fin.natAdd p j, by simpa [finAppendCube] using hj⟩

private def cubeProdToSphere (p q : ℕ) :
    C((I^(Fin (p + 1))) × (I^(Fin (q + 1))), MooreSphere (p + 1) × MooreSphere (q + 1)) :=
  (cubeToSphere (p + 1)).prodMap (cubeToSphere (q + 1))

private lemma isQuotientMap_cubeProdToSphere (p q : ℕ) :
    IsQuotientMap (cubeProdToSphere p q) :=
  (cubeProdToSphere p q).continuous.isClosedMap.isQuotientMap (cubeProdToSphere p q).continuous
    ((cubeToSphere_surjective (p + 1)).prodMap (cubeToSphere_surjective (q + 1)))

private lemma factorsThrough_sphereSmash (p q : ℕ) :
    Function.FactorsThrough
      ((cubeToSphere (p + 1 + (q + 1))).comp (finAppendCube (p + 1) (q + 1)))
      (cubeProdToSphere p q) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx : cubeToSphere (p + 1) x₁ = cubeToSphere (p + 1) x₂ := congrArg Prod.fst h
  have hy : cubeToSphere (q + 1) y₁ = cubeToSphere (q + 1) y₂ := congrArg Prod.snd h
  rcases cubeToSphere_eq_cubeToSphere_iff.1 hx with rfl | ⟨hx₁, hx₂⟩
  · rcases cubeToSphere_eq_cubeToSphere_iff.1 hy with rfl | ⟨hy₁, hy₂⟩
    · rfl
    · exact cubeToSphere_eq_cubeToSphere_iff.2 (Or.inr
        ⟨(finAppendCube_mem_boundary_iff _ _ _ _).2 (Or.inr hy₁),
         (finAppendCube_mem_boundary_iff _ _ _ _).2 (Or.inr hy₂)⟩)
  · exact cubeToSphere_eq_cubeToSphere_iff.2 (Or.inr
      ⟨(finAppendCube_mem_boundary_iff _ _ _ _).2 (Or.inl hx₁),
       (finAppendCube_mem_boundary_iff _ _ _ _).2 (Or.inl hx₂)⟩)

/-- Canonical sphere smash quotient map `S^{p+1} × S^{q+1} → S^{p+1+(q+1)}` collapsing
`S^{p+1} ∨ S^{q+1}` to the north pole (`\label{def:sct-ssc-sphere-smash}`). -/
def sphereSmashMap (p q : ℕ) :
    C(MooreSphere (p + 1) × MooreSphere (q + 1), MooreSphere (p + 1 + (q + 1))) :=
  (isQuotientMap_cubeProdToSphere p q).lift
    ((cubeToSphere (p + 1 + (q + 1))).comp (finAppendCube (p + 1) (q + 1)))
    (factorsThrough_sphereSmash p q)

@[simp]
theorem sphereSmashMap_cubeToSphere (p q : ℕ) (x : I^(Fin (p + 1))) (y : I^(Fin (q + 1))) :
    sphereSmashMap p q (cubeToSphere (p + 1) x, cubeToSphere (q + 1) y) =
      cubeToSphere (p + 1 + (q + 1)) (Fin.addCases x y) :=
  DFunLike.congr_fun ((isQuotientMap_cubeProdToSphere p q).lift_comp _
    (factorsThrough_sphereSmash p q)) (x, y)

@[simp]
theorem sphereSmashMap_northPole_left (p q : ℕ) (b : MooreSphere (q + 1)) :
    sphereSmashMap p q (sphereNorthPole (p + 1), b) = sphereNorthPole (p + 1 + (q + 1)) := by
  obtain ⟨y, rfl⟩ := cubeToSphere_surjective (q + 1) b
  rw [← cubeToSphere_eq_sphereNorthPole_iff.2 (zero_mem_cubeBoundary (N := Fin (p + 1))),
    sphereSmashMap_cubeToSphere, cubeToSphere_eq_sphereNorthPole_iff]
  exact (finAppendCube_mem_boundary_iff (p + 1) (q + 1) _ y).2
    (Or.inl (zero_mem_cubeBoundary (N := Fin (p + 1))))

@[simp]
theorem sphereSmashMap_northPole_right (p q : ℕ) (a : MooreSphere (p + 1)) :
    sphereSmashMap p q (a, sphereNorthPole (q + 1)) = sphereNorthPole (p + 1 + (q + 1)) := by
  obtain ⟨x, rfl⟩ := cubeToSphere_surjective (p + 1) a
  rw [← cubeToSphere_eq_sphereNorthPole_iff.2 (zero_mem_cubeBoundary (N := Fin (q + 1))),
    sphereSmashMap_cubeToSphere, cubeToSphere_eq_sphereNorthPole_iff]
  exact (finAppendCube_mem_boundary_iff (p + 1) (q + 1) x _).2
    (Or.inr (zero_mem_cubeBoundary (N := Fin (q + 1))))

/-- Canonical pointed homeomorphism `S^{p+1} ∧ S^{q+1} ≃ₜ S^{p+1+(q+1)}`
(`\label{def:sct-ssc-sphere-smash}`). -/
def sphereSmashHomeo (p q : ℕ) :
    SmashProduct (MooreSphere (p + 1)) (sphereNorthPole (p + 1))
      (MooreSphere (q + 1)) (sphereNorthPole (q + 1)) ≃ₜ MooreSphere (p + 1 + (q + 1)) := by
  let toF : C(SmashProduct (MooreSphere (p + 1)) (sphereNorthPole (p + 1))
      (MooreSphere (q + 1)) (sphereNorthPole (q + 1)), MooreSphere (p + 1 + (q + 1))) :=
    SmashProduct.lift (sphereSmashMap p q) (sphereNorthPole (p + 1 + (q + 1)))
      (sphereSmashMap_northPole_left p q) (sphereSmashMap_northPole_right p q)
  have hbij : Function.Bijective toF := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      induction u with | hmk a =>
      induction v with | hmk b =>
      obtain ⟨a₁, b₁⟩ := a
      obtain ⟨a₂, b₂⟩ := b
      obtain ⟨x₁, rfl⟩ := cubeToSphere_surjective (p + 1) a₁
      obtain ⟨y₁, rfl⟩ := cubeToSphere_surjective (q + 1) b₁
      obtain ⟨x₂, rfl⟩ := cubeToSphere_surjective (p + 1) a₂
      obtain ⟨y₂, rfl⟩ := cubeToSphere_surjective (q + 1) b₂
      have h1 : cubeToSphere (p + 1 + (q + 1)) (finAppendCube (p + 1) (q + 1) (x₁, y₁)) =
          cubeToSphere (p + 1 + (q + 1)) (finAppendCube (p + 1) (q + 1) (x₂, y₂)) := by
        simpa only [toF, SmashProduct.lift_mk, sphereSmashMap_cubeToSphere, finAppendCube,
          ContinuousMap.coe_mk] using huv
      rw [SmashProduct.mk_eq_mk_iff]
      rcases cubeToSphere_eq_cubeToSphere_iff.1 h1 with heq | ⟨hb₁, hb₂⟩
      · left
        exact Prod.ext
          (congrArg (cubeToSphere (p + 1)) (funext fun j ↦ by
            simpa [finAppendCube] using congrFun heq (Fin.castAdd (q + 1) j)))
          (congrArg (cubeToSphere (q + 1)) (funext fun j ↦ by
            simpa [finAppendCube] using congrFun heq (Fin.natAdd (p + 1) j)))
      · right
        rw [finAppendCube_mem_boundary_iff] at hb₁ hb₂
        exact ⟨hb₁.imp cubeToSphere_eq_sphereNorthPole_iff.2 cubeToSphere_eq_sphereNorthPole_iff.2,
          hb₂.imp cubeToSphere_eq_sphereNorthPole_iff.2 cubeToSphere_eq_sphereNorthPole_iff.2⟩
    · intro s
      obtain ⟨z, rfl⟩ := cubeToSphere_surjective (p + 1 + (q + 1)) s
      let x : I^(Fin (p + 1)) := fun j ↦ z (Fin.castAdd (q + 1) j)
      let y : I^(Fin (q + 1)) := fun j ↦ z (Fin.natAdd (p + 1) j)
      refine ⟨SmashProduct.mk _ _ (cubeToSphere (p + 1) x, cubeToSphere (q + 1) y), ?_⟩
      dsimp only [toF]
      rw [SmashProduct.lift_mk, sphereSmashMap_cubeToSphere]
      congr 1
      funext i
      exact Fin.addCases (fun _ ↦ by simp [x]) (fun _ ↦ by simp [y]) i
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toF hbij) toF.continuous

@[simp]
theorem sphereSmashHomeo_mk (p q : ℕ) (a : MooreSphere (p + 1)) (b : MooreSphere (q + 1)) :
    sphereSmashHomeo p q
        (SmashProduct.mk (sphereNorthPole (p + 1)) (sphereNorthPole (q + 1)) (a, b)) =
      sphereSmashMap p q (a, b) := by
  change SmashProduct.lift (sphereSmashMap p q) _ _ _ (SmashProduct.mk _ _ (a, b)) = _
  rw [SmashProduct.lift_mk]

@[simp]
theorem sphereSmashHomeo_basepoint (p q : ℕ) :
    sphereSmashHomeo p q
        (SmashProduct.basepoint (sphereNorthPole (p + 1)) (sphereNorthPole (q + 1))) =
      sphereNorthPole (p + 1 + (q + 1)) := by
  change SmashProduct.lift (sphereSmashMap p q) _ _ _ (SmashProduct.basepoint _ _) = _
  rw [SmashProduct.lift_basepoint]

end SphereSmashHomeomorphism

/-! ### 2. Top Integral Homology Isomorphism and Cross-Product Sign Law -/

section CrossProductSignLaw

private abbrev sphereOpenHemisphere (n : ℕ) : Set (MooreSphere (n + 1)) :=
  {s | 0 < inner ℝ (s : EuclideanSpace ℝ (Fin (n + 2))) (sphereNorthPole (n + 1))}

private lemma isOpen_sphereOpenHemisphere (n : ℕ) : IsOpen (sphereOpenHemisphere n) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

private lemma northPole_mem_sphereOpenHemisphere (n : ℕ) :
    sphereNorthPole (n + 1) ∈ sphereOpenHemisphere n := by
  change 0 < inner ℝ (sphereNorthPole (n + 1) : EuclideanSpace ℝ (Fin (n + 2)))
    (sphereNorthPole (n + 1))
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

private lemma sphereOpenHemisphere_contractible (n : ℕ) :
    Nonempty ((ContinuousMap.id (sphereOpenHemisphere n)).HomotopyRel
      (.const (sphereOpenHemisphere n)
        ⟨sphereNorthPole (n + 1), northPole_mem_sphereOpenHemisphere n⟩)
      {⟨sphereNorthPole (n + 1), northPole_mem_sphereOpenHemisphere n⟩}) := by
  let N := sphereNorthPole (n + 1)
  let U := sphereOpenHemisphere n
  have hN : ‖(N : EuclideanSpace ℝ (Fin (n + 2)))‖ = 1 := norm_eq_of_mem_sphere N
  have hNU : N ∈ U := northPole_mem_sphereOpenHemisphere n
  let raw : I × U → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun q ↦ (1 - (q.1 : ℝ)) • (q.2.1 : EuclideanSpace ℝ (Fin (n + 2))) + (q.1 : ℝ) • N
  have hraw_in (q : I × U) : 0 < inner ℝ (raw q) N := by
    have hqpos : 0 < inner ℝ (q.2.1 : EuclideanSpace ℝ (Fin (n + 2))) N := q.2.2
    dsimp only [raw]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN]
    rcases eq_or_lt_of_le q.1.2.1 with heq | hp
    · rw [← heq]
      nlinarith [q.1.2.2]
    · nlinarith [q.1.2.1, q.1.2.2]
  have hraw_ne (q : I × U) : raw q ≠ 0 := fun h ↦
    lt_irrefl 0 (by simpa [h] using hraw_in q)
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hnorm_cont : Continuous fun q : I × U ↦ ‖raw q‖⁻¹ • raw q :=
    ((continuous_norm.comp hraw_cont).inv₀ fun q ↦ norm_ne_zero_iff.2 (hraw_ne q)).smul hraw_cont
  have hmemS (q : I × U) : ‖raw q‖⁻¹ • raw q ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 (hraw_ne q))),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hraw_ne q))])
  have hmemU (q : I × U) : (⟨‖raw q‖⁻¹ • raw q, hmemS q⟩ : MooreSphere (n + 1)) ∈ U := by
    change 0 < inner ℝ (‖raw q‖⁻¹ • raw q) N
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hraw_ne q))) (hraw_in q)
  refine ⟨{
    toFun := fun q ↦ ⟨⟨‖raw q‖⁻¹ • raw q, hmemS q⟩, hmemU q⟩
    continuous_toFun := (hnorm_cont.subtype_mk hmemS).subtype_mk hmemU
    map_zero_left := fun u ↦ Subtype.ext <| Subtype.ext <| by
      have hr : raw (0, u) = (u.1 : EuclideanSpace ℝ (Fin (n + 2))) := by simp [raw]
      change ‖raw (0, u)‖⁻¹ • raw (0, u) = _
      rw [hr, norm_eq_of_mem_sphere u.1, inv_one, one_smul]
      rfl
    map_one_left := fun u ↦ Subtype.ext <| Subtype.ext <| by
      have hr : raw (1, u) = N := by simp [raw]
      change ‖raw (1, u)‖⁻¹ • raw (1, u) = N
      rw [hr, hN, inv_one, one_smul]
    prop' := fun s u hu ↦ by
      rcases mem_singleton_iff.1 hu with rfl
      refine Subtype.ext <| Subtype.ext ?_
      have hr : raw (s, ⟨N, hNU⟩) = N := by
        change (1 - (s : ℝ)) • (N : EuclideanSpace ℝ (Fin (n + 2))) + (s : ℝ) • N = N
        rw [← add_smul, sub_add_cancel, one_smul]
      change ‖raw (s, ⟨N, hNU⟩)‖⁻¹ • raw (s, ⟨N, hNU⟩) = _
      rw [hr, hN, inv_one, one_smul]
      rfl }⟩

private def cubeCenter (N : ℕ) : I^(Fin N) :=
  fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

private lemma cubeCenter_not_mem_boundary {N : ℕ} : cubeCenter N ∉ Cube.boundary (Fin N) := by
  rintro ⟨i, hi⟩
  rcases hi with h0 | h1
  · exact absurd (congrArg Subtype.val h0) (by norm_num [cubeCenter])
  · exact absurd (congrArg Subtype.val h1) (by norm_num [cubeCenter])

private def prodSpheresWedge (p q : ℕ) : Set (MooreSphere (p + 1) × MooreSphere (q + 1)) :=
  ({sphereNorthPole (p + 1)} ×ˢ univ) ∪ (univ ×ˢ {sphereNorthPole (q + 1)})

private def prodSpheresCenter (p q : ℕ) : MooreSphere (p + 1) × MooreSphere (q + 1) :=
  (cubeToSphere (p + 1) (cubeCenter (p + 1)), cubeToSphere (q + 1) (cubeCenter (q + 1)))

private lemma prodSpheresCenter_not_mem_wedge (p q : ℕ) :
    prodSpheresCenter p q ∉ prodSpheresWedge p q := by
  rintro (⟨h1, -⟩ | ⟨-, h2⟩)
  · exact cubeCenter_not_mem_boundary (cubeToSphere_eq_sphereNorthPole_iff.1 h1)
  · exact cubeCenter_not_mem_boundary (cubeToSphere_eq_sphereNorthPole_iff.1 h2)

private lemma wedge_homotopyEquiv_compl_center (p q : ℕ) :
    let W := prodSpheresWedge p q
    let C : Set (MooreSphere (p + 1) × MooreSphere (q + 1)) := {prodSpheresCenter p q}ᶜ
    let incl : C(W, C) := ⟨fun u ↦ ⟨u.1, fun h ↦ prodSpheresCenter_not_mem_wedge p q (h ▸ u.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
    ∃ r : C(C, W), (r.comp incl).Homotopic (.id W) ∧ (incl.comp r).Homotopic (.id C) := by
  intro W C incl
  let P := p + 1
  let Q := q + 1
  let N := P + Q
  have hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let splitCube : (I^(Fin N)) ≃ₜ (I^(Fin P)) × (I^(Fin Q)) :=
    { toFun := fun z ↦ (fun i ↦ z (Fin.castAdd Q i), fun j ↦ z (Fin.natAdd P j))
      invFun := finAppendCube P Q
      left_inv := fun z ↦ funext fun i ↦ Fin.addCases (fun _ ↦ by simp [finAppendCube])
        (fun _ ↦ by simp [finAppendCube]) i
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun _ ↦ by simp [finAppendCube])
        (funext fun _ ↦ by simp [finAppendCube])
      continuous_toFun := (continuous_pi fun _ ↦ continuous_apply _).prodMk
        (continuous_pi fun _ ↦ continuous_apply _)
      continuous_invFun := (finAppendCube P Q).continuous }
  let π : C(I^(Fin N), MooreSphere P × MooreSphere Q) :=
    (cubeProdToSphere p q).comp (toCMap splitCube)
  have hπ_quot : IsQuotientMap π :=
    (isQuotientMap_cubeProdToSphere p q).comp splitCube.isQuotientMap
  have hπ_mem_W (z : I^(Fin N)) : π z ∈ W ↔ z ∈ Cube.boundary (Fin N) := by
    simp only [W, prodSpheresWedge, mem_union, mem_prod, mem_singleton_iff, mem_univ,
      and_true, true_and]
    change cubeToSphere P (splitCube z).1 = sphereNorthPole P ∨
        cubeToSphere Q (splitCube z).2 = sphereNorthPole Q ↔ _
    rw [cubeToSphere_eq_sphereNorthPole_iff, cubeToSphere_eq_sphereNorthPole_iff,
      ← finAppendCube_mem_boundary_iff P Q (splitCube z).1 (splitCube z).2]
    have hs : finAppendCube P Q (splitCube z) = z := splitCube.left_inv z
    rw [hs]
  have hπ_eq_center (z : I^(Fin N)) : π z = prodSpheresCenter p q ↔ z = cubeCenter N := by
    constructor
    · intro h
      have hx : (splitCube z).1 = cubeCenter P :=
        (cubeToSphere_eq_cubeToSphere_iff.1 (congrArg Prod.fst h)).resolve_right
          fun hc ↦ cubeCenter_not_mem_boundary hc.2
      have hy : (splitCube z).2 = cubeCenter Q :=
        (cubeToSphere_eq_cubeToSphere_iff.1 (congrArg Prod.snd h)).resolve_right
          fun hc ↦ cubeCenter_not_mem_boundary hc.2
      have hs : finAppendCube P Q (splitCube z) = z := splitCube.left_inv z
      rw [← hs, show splitCube z = (cubeCenter P, cubeCenter Q) from Prod.ext hx hy]
      funext i
      exact Fin.addCases (fun _ ↦ by simp [finAppendCube, cubeCenter])
        (fun _ ↦ by simp [finAppendCube, cubeCenter]) i
    · rintro rfl
      exact Prod.ext (congrArg (cubeToSphere P) rfl) (congrArg (cubeToSphere Q) rfl)
  let D : Set (I^(Fin N)) := {cubeCenter N}ᶜ
  have hCopen : IsOpen C := isOpen_compl_singleton
  have hπ_maps : MapsTo π D C := fun z hz h ↦ hz ((hπ_eq_center z).1 h)
  have hπ_pre : π ⁻¹' C = D := by
    ext z
    exact not_congr (hπ_eq_center z)
  let πD : C(D, C) := ⟨fun z ↦ ⟨π z.1, hπ_maps z.2⟩,
    (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπD_quot : IsQuotientMap πD := by
    have hq := hπ_quot.restrictPreimage_isOpen hCopen
    let e : (π ⁻¹' C : Set (I^(Fin N))) ≃ₜ D := Homeomorph.setCongr hπ_pre
    exact hq.comp e.symm.isQuotientMap
  let M : D → ℝ := fun z ↦ Finset.univ.sup' hNne fun i ↦ |(z.1 i : ℝ) - 1 / 2|
  have hM_cont : Continuous M := by
    have hsup : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
        Continuous (fun z : D ↦ s.sup' hs fun i ↦ |(z.1 i : ℝ) - 1 / 2|) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton i =>
        have hsing : ∀ hne, (fun z : D ↦ ({i} : Finset (Fin N)).sup' hne
            fun j ↦ |(z.1 j : ℝ) - 1 / 2|) = fun z : D ↦ |(z.1 i : ℝ) - 1 / 2| :=
          fun _ ↦ funext fun z ↦ Finset.sup'_singleton (fun j ↦ |(z.1 j : ℝ) - 1 / 2|)
        rw [hsing]
        exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub
          continuous_const).abs
      | cons i t hi ht ih =>
        have hstep : ∀ hne, (fun z : D ↦ (t.cons i hi).sup' hne fun j ↦ |(z.1 j : ℝ) - 1 / 2|) =
            fun z : D ↦ max |(z.1 i : ℝ) - 1 / 2| (t.sup' ht fun j ↦ |(z.1 j : ℝ) - 1 / 2|) :=
          fun _ ↦ funext fun z ↦ Finset.sup'_cons ht (fun j ↦ |(z.1 j : ℝ) - 1 / 2|)
        rw [hstep]
        exact (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).sub
          continuous_const).abs).max ih
    exact hsup Finset.univ hNne
  have hM_pos (z : D) : 0 < M z := by
    obtain ⟨i, hi⟩ : ∃ i : Fin N, z.1 i ≠ cubeCenter N i := by
      by_contra h
      push Not at h
      exact z.2 (funext h)
    exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 fun heq ↦ hi (Subtype.ext heq)))
      (Finset.le_sup' (fun j ↦ |(z.1 j : ℝ) - 1 / 2|) (Finset.mem_univ i))
  have hM_le (z : D) : M z ≤ 1 / 2 :=
    Finset.sup'_le hNne _ fun i _ ↦ abs_le.2 ⟨by linarith [(z.1 i).2.1], by linarith [(z.1 i).2.2]⟩
  have hM_bdry (z : D) (hz : z.1 ∈ Cube.boundary (Fin N)) : M z = 1 / 2 := by
    obtain ⟨i, hi⟩ := hz
    refine le_antisymm (hM_le z) ?_
    have habs : |(z.1 i : ℝ) - 1 / 2| = 1 / 2 :=
      hi.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by norm_num [h1])
    rw [← habs]
    exact Finset.le_sup' (fun j ↦ |(z.1 j : ℝ) - 1 / 2|) (Finset.mem_univ i)
  let lam : I × D → ℝ := fun q ↦ (1 - (q.1 : ℝ)) + (q.1 : ℝ) / (2 * M q.2)
  have hlam_ge (q : I × D) : 1 ≤ lam q := by
    have hdiv : 1 ≤ 1 / (2 * M q.2) :=
      (one_le_div (by linarith [hM_pos q.2])).2 (by linarith [hM_le q.2])
    have h1 : (q.1 : ℝ) ≤ (q.1 : ℝ) / (2 * M q.2) := by
      rw [div_eq_mul_inv]
      nlinarith [q.1.2.1, show 1 ≤ (2 * M q.2)⁻¹ by simpa [one_div] using hdiv]
    dsimp only [lam]
    linarith
  have hlam_cont : Continuous lam :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div
        (continuous_const.mul (hM_cont.comp continuous_snd)) fun q ↦ by linarith [hM_pos q.2])
  have hH_mem (q : I × D) (i : Fin N) :
      (1 / 2 : ℝ) + lam q * ((q.2.1 i : ℝ) - 1 / 2) ∈ I := by
    have hle : |(q.2.1 i : ℝ) - 1 / 2| ≤ M q.2 :=
      Finset.le_sup' (fun j ↦ |(q.2.1 j : ℝ) - 1 / 2|) (Finset.mem_univ i)
    have hmul : lam q * M q.2 ≤ 1 / 2 := by
      have hm : lam q * M q.2 = (1 - (q.1 : ℝ)) * M q.2 + (q.1 : ℝ) / 2 := by
        dsimp only [lam]
        have hpos : M q.2 ≠ 0 := (hM_pos q.2).ne'
        field_simp [hpos]
      rw [hm]
      nlinarith [q.1.2.1, q.1.2.2, hM_le q.2]
    have habs : |lam q * ((q.2.1 i : ℝ) - 1 / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hlam_ge q])]
      exact le_trans (mul_le_mul_of_nonneg_left hle (by linarith [hlam_ge q])) hmul
    rcases abs_le.1 habs with ⟨hlo, hhi⟩
    exact Set.mem_Icc.2 ⟨by linarith, by linarith⟩
  let Hcube : I × D → I^(Fin N) :=
    fun q i ↦ ⟨1 / 2 + lam q * ((q.2.1 i : ℝ) - 1 / 2), hH_mem q i⟩
  have hHcube_D (q : I × D) : Hcube q ∈ D := by
    intro heq
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hNne (fun j ↦ |(q.2.1 j : ℝ) - 1 / 2|)
    have h0 := congrArg Subtype.val (congrFun heq i)
    change (1 / 2 : ℝ) + lam q * ((q.2.1 i : ℝ) - 1 / 2) = 1 / 2 at h0
    have hmul0 : lam q * ((q.2.1 i : ℝ) - 1 / 2) = 0 := by linarith
    have hz : (q.2.1 i : ℝ) - 1 / 2 = 0 :=
      (mul_eq_zero.1 hmul0).resolve_left (by linarith [hlam_ge q])
    have hM0 : M q.2 = 0 := by
      change Finset.univ.sup' hNne (fun j ↦ |(q.2.1 j : ℝ) - 1 / 2|) = 0
      rw [hi, hz, abs_zero]
    exact (hM_pos q.2).ne' hM0
  have hHcube_cont : Continuous fun q : I × D ↦ (⟨Hcube q, hHcube_D q⟩ : D) :=
    (continuous_pi fun i ↦ (continuous_const.add (hlam_cont.mul
      ((continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))).sub
          continuous_const))).subtype_mk _).subtype_mk _
  have hHcube_zero (z : D) : Hcube (0, z) = z.1 := funext fun i ↦ Subtype.ext <| by
    change (1 / 2 : ℝ) + ((1 - (0 : ℝ)) + (0 : ℝ) / (2 * M z)) * ((z.1 i : ℝ) - 1 / 2) = z.1 i
    ring
  have hHcube_bdry (s : I) (z : D) (hz : z.1 ∈ Cube.boundary (Fin N)) : Hcube (s, z) = z.1 :=
    funext fun i ↦ Subtype.ext <| by
      have hlam1 : lam (s, z) = 1 := by
        dsimp only [lam]
        rw [hM_bdry z hz]
        ring
      change (1 / 2 : ℝ) + lam (s, z) * ((z.1 i : ℝ) - 1 / 2) = z.1 i
      rw [hlam1]
      ring
  have hHcube_one_bdry (z : D) : Hcube (1, z) ∈ Cube.boundary (Fin N) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hNne (fun j ↦ |(z.1 j : ℝ) - 1 / 2|)
    refine ⟨i, ?_⟩
    have hlam1 : lam (1, z) = 1 / (2 * M z) := by
      dsimp only [lam]
      simp
    have habs : |(Hcube (1, z) i : ℝ) - 1 / 2| = 1 / 2 := by
      change |(1 / 2 : ℝ) + lam (1, z) * ((z.1 i : ℝ) - 1 / 2) - 1 / 2| = 1 / 2
      rw [add_sub_cancel_left, hlam1, abs_mul, abs_of_pos (by positivity [hM_pos z]),
        show |(z.1 i : ℝ) - 1 / 2| = M z from hi.symm]
      have hpos : M z ≠ 0 := (hM_pos z).ne'
      field_simp [hpos]
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · exact Or.inr (Subtype.ext (show (Hcube (1, z) i : ℝ) = 1 by linarith))
    · exact Or.inl (Subtype.ext (show (Hcube (1, z) i : ℝ) = 0 by linarith))
  have hH_fac : ∀ (s : I) (z₁ z₂ : D), πD z₁ = πD z₂ →
      πD ⟨Hcube (s, z₁), hHcube_D (s, z₁)⟩ = πD ⟨Hcube (s, z₂), hHcube_D (s, z₂)⟩ := by
    intro s z₁ z₂ h
    have hp : π z₁.1 = π z₂.1 := congrArg Subtype.val h
    by_cases hb₁ : z₁.1 ∈ Cube.boundary (Fin N)
    · have hb₂ : z₂.1 ∈ Cube.boundary (Fin N) := (hπ_mem_W z₂.1).1 (hp ▸ (hπ_mem_W z₁.1).2 hb₁)
      exact Subtype.ext (by
        change π (Hcube (s, z₁)) = π (Hcube (s, z₂))
        rw [hHcube_bdry s z₁ hb₁, hHcube_bdry s z₂ hb₂, hp])
    · have heq : z₁ = z₂ := Subtype.ext <| by
        have h1 := cubeToSphere_eq_cubeToSphere_iff.1 (congrArg Prod.fst hp)
        have h2 := cubeToSphere_eq_cubeToSphere_iff.1 (congrArg Prod.snd hp)
        have hnot1 : (splitCube z₁.1).1 ∉ Cube.boundary (Fin P) := fun hb ↦
          hb₁ ((hπ_mem_W z₁.1).1 (Or.inl ⟨cubeToSphere_eq_sphereNorthPole_iff.2 hb, trivial⟩))
        have hnot2 : (splitCube z₁.1).2 ∉ Cube.boundary (Fin Q) := fun hb ↦
          hb₁ ((hπ_mem_W z₁.1).1 (Or.inr ⟨trivial, cubeToSphere_eq_sphereNorthPole_iff.2 hb⟩))
        have hx : (splitCube z₁.1).1 = (splitCube z₂.1).1 := h1.resolve_right fun hc ↦ hnot1 hc.1
        have hy : (splitCube z₁.1).2 = (splitCube z₂.1).2 := h2.resolve_right fun hc ↦ hnot2 hc.1
        exact splitCube.injective (Prod.ext hx hy)
      rw [heq]
  let rCube : C(D, W) := ⟨fun z ↦ ⟨π (Hcube (1, z)), (hπ_mem_W _).2 (hHcube_one_bdry z)⟩,
    (π.continuous.comp ((continuous_subtype_val.comp hHcube_cont).comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hr_fac : Function.FactorsThrough rCube πD := fun z₁ z₂ h ↦
    Subtype.ext (congrArg (Subtype.val : C → _) (hH_fac 1 z₁ z₂ h))
  let r : C(C, W) := hπD_quot.lift rCube hr_fac
  have hr_apply (z : D) : r (πD z) = rCube z :=
    DFunLike.congr_fun (hπD_quot.lift_comp rCube hr_fac) z
  have hleft : r.comp incl = ContinuousMap.id W := by
    refine ContinuousMap.ext fun w ↦ ?_
    obtain ⟨z, hz⟩ := hπD_quot.surjective (incl w)
    have hzb : z.1 ∈ Cube.boundary (Fin N) := (hπ_mem_W z.1).1 (by
      have hval : π z.1 = w.1 := congrArg Subtype.val hz
      rw [hval]
      exact w.2)
    rw [ContinuousMap.comp_apply, ← hz, hr_apply]
    apply Subtype.ext
    change π (Hcube (1, z)) = w.1
    rw [hHcube_bdry 1 z hzb]
    exact congrArg Subtype.val hz
  let Hraw : (πD).Homotopy ((incl.comp r).comp πD) :=
    { toFun := fun q ↦ πD ⟨Hcube q, hHcube_D q⟩
      continuous_toFun := πD.continuous.comp hHcube_cont
      map_zero_left := fun z ↦ Subtype.ext (by
        change π (Hcube (0, z)) = π z.1
        rw [hHcube_zero])
      map_one_left := fun z ↦ Subtype.ext (by
        change π (Hcube (1, z)) = (r (πD z)).1
        rw [hr_apply]
        rfl) }
  have hright : (ContinuousMap.id C).Homotopic (incl.comp r) :=
    ⟨hπD_quot.liftHomotopy Hraw hH_fac (g₀ := ContinuousMap.id C) (g₁ := incl.comp r)
      (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  exact ⟨r, hleft ▸ ContinuousMap.Homotopic.refl _, hright.symm⟩

private lemma isIso_sphereSmashMap_rel (p q : ℕ) :
    let X := TopCat.of (MooreSphere (p + 1) × MooreSphere (q + 1))
    let Y := TopCat.of (MooreSphere (p + 1 + (q + 1)))
    let f : X ⟶ Y := TopCat.ofHom (sphereSmashMap p q)
    let z₀ := prodSpheresCenter p q
    let w₀ := sphereSmashMap p q z₀
    ∃ hMapsC : MapsTo f ({z₀}ᶜ : Set X) ({w₀}ᶜ : Set Y),
      IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (X := X) (Y := Y) f hMapsC)
        (ModuleCat.of ℤ ℤ) (p + 1 + (q + 1))) := by
  intro X Y f z₀ w₀
  let P := p + 1
  let Q := q + 1
  let N := P + Q
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let W := prodSpheresWedge p q
  let U : Set X := Wᶜ
  let V : Set Y := ({sphereNorthPole N}ᶜ : Set Y)
  have hUopen : IsOpen U :=
    ((isClosed_singleton.prod isClosed_univ).union
      (isClosed_univ.prod isClosed_singleton)).isOpen_compl
  have hVopen : IsOpen V := isOpen_compl_singleton
  have hz₀U : z₀ ∈ U := prodSpheresCenter_not_mem_wedge p q
  have hMapsU : MapsTo f U V := by
    intro z hz hfz
    obtain ⟨a, b⟩ := z
    obtain ⟨x, rfl⟩ := cubeToSphere_surjective P a
    obtain ⟨y, rfl⟩ := cubeToSphere_surjective Q b
    have hbd : finAppendCube P Q (x, y) ∈ Cube.boundary (Fin N) := by
      have : sphereSmashMap p q (cubeToSphere P x, cubeToSphere Q y) = sphereNorthPole N := hfz
      rw [sphereSmashMap_cubeToSphere, cubeToSphere_eq_sphereNorthPole_iff] at this
      exact this
    rcases (finAppendCube_mem_boundary_iff P Q x y).1 hbd with hx | hy
    · exact hz (Or.inl ⟨cubeToSphere_eq_sphereNorthPole_iff.2 hx, trivial⟩)
    · exact hz (Or.inr ⟨trivial, cubeToSphere_eq_sphereNorthPole_iff.2 hy⟩)
  have hU_inj : InjOn f U := by
    intro a ha b hb hab
    have hsm : sphereSmashHomeo p q (SmashProduct.mk _ _ a) =
        sphereSmashHomeo p q (SmashProduct.mk _ _ b) := by
      rw [sphereSmashHomeo_mk, sphereSmashHomeo_mk]
      exact hab
    rcases SmashProduct.mk_eq_mk_iff.1 ((sphereSmashHomeo p q).injective hsm) with rfl | ⟨h1, -⟩
    · rfl
    · exact absurd (h1.elim (fun hx ↦ Or.inl ⟨hx, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩)) ha
  have hW_map (z : MooreSphere P × MooreSphere Q) (hz : z ∈ W) : f z = sphereNorthPole N := by
    rcases hz with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [show z = (sphereNorthPole P, z.2) from Prod.ext (mem_singleton_iff.1 h1) rfl]
      exact sphereSmashMap_northPole_left p q z.2
    · rw [show z = (z.1, sphereNorthPole Q) from Prod.ext rfl (mem_singleton_iff.1 h2)]
      exact sphereSmashMap_northPole_right p q z.1
  have hU_surj : SurjOn f U V := by
    intro y hy
    obtain ⟨u, rfl⟩ := (sphereSmashHomeo p q).surjective y
    induction u with | hmk z =>
    exact ⟨z, fun hz ↦ hy ((sphereSmashHomeo_mk p q z.1 z.2).trans (hW_map z hz)),
      (sphereSmashHomeo_mk p q z.1 z.2).symm⟩
  have hMapsC : MapsTo f ({z₀}ᶜ : Set X) ({w₀}ᶜ : Set Y) := fun z hz hfz ↦ by
    by_cases hzU : z ∈ U
    · exact hz (hU_inj hzU hz₀U hfz)
    · exact hMapsU hz₀U (hfz.symm.trans (hW_map z (not_not.1 hzU)))
  let eUV : TopCat.of U ≃ₜ TopCat.of V :=
    let eEq : U ≃ V := Equiv.ofBijective hMapsU.restrict
      ⟨fun a b h ↦ Subtype.ext (hU_inj a.2 b.2 (congrArg Subtype.val h)),
       fun b ↦ by
         obtain ⟨a, haU, hab⟩ := hU_surj b.2
         exact ⟨⟨a, haU⟩, Subtype.ext hab⟩⟩
    Homeomorph.mk eEq (f.hom.continuous.restrict hMapsU)
      (continuous_iff_isClosed.2 fun K hK ↦ by
        obtain ⟨K₀, hK₀, rfl⟩ := isClosed_induced_iff.1 hK
        have himg : eEq.symm ⁻¹' (Subtype.val ⁻¹' K₀) = Subtype.val ⁻¹' (f '' K₀) := by
          ext v
          simp only [mem_preimage, mem_image]
          refine ⟨fun hv ↦ ⟨(eEq.symm v).1, hv, congrArg Subtype.val (eEq.apply_symm_apply v)⟩,
            fun ⟨a, haK, hav⟩ ↦ ?_⟩
          have haU : a ∈ U := fun hnot ↦ v.2 (hav.symm.trans (hW_map a hnot))
          have heq : (⟨a, haU⟩ : U) = eEq.symm v :=
            eEq.injective ((Subtype.ext hav).trans (eEq.apply_symm_apply v).symm)
          exact heq ▸ haK
        change IsClosed (eEq.symm ⁻¹' (Subtype.val ⁻¹' K₀))
        rw [himg]
        exact (f.hom.continuous.isClosedMap K₀ hK₀).preimage continuous_subtype_val)
  let sM := TopPair.ofSubsetMap (X := X) (Y := Y) f hMapsC
  let iM := TopPair.interPairMap (X := X) (Y := Y) f hMapsU hMapsC
  let eM := TopPair.excisionMap (X := X) U ({z₀}ᶜ : Set X)
  have hIsoInter : IsIso (TopPair.singularHomologyMap iM M_Z N) := by
    let invP : TopPair.interPair (X := Y) V ({w₀}ᶜ : Set Y) ⟶
        TopPair.interPair (X := X) U ({z₀}ᶜ : Set X) :=
      TopPair.ofSubsetMap (TopCat.ofHom (toCMap eUV.symm)) fun v hv hfx ↦ hv <|
        (congrArg Subtype.val (eUV.apply_symm_apply v)).symm.trans (congrArg f hfx)
    have hinv : TopPair.Hom.fst invP = TopCat.ofHom (toCMap eUV.symm) :=
      TopPair.ofSubsetMap_fst _ _
    let isoUV : TopPair.interPair (X := X) U ({z₀}ᶜ : Set X) ≅
        TopPair.interPair (X := Y) V ({w₀}ᶜ : Set Y) :=
      { hom := iM, inv := invP,
        hom_inv_id := by
          apply TopPair.hom_ext_of_fst
          apply TopCat.ext
          intro z
          rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
          change (TopPair.Hom.fst invP) (TopPair.Hom.fst iM z) = z
          rw [hinv, show TopPair.Hom.fst iM z = eUV z from
            Subtype.ext (TopPair.interPairMap_fst_apply _ _ _ z)]
          exact eUV.symm_apply_apply z
        inv_hom_id := by
          apply TopPair.hom_ext_of_fst
          apply TopCat.ext
          intro v
          rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
          change (TopPair.Hom.fst iM) (TopPair.Hom.fst invP v) = v
          rw [hinv]
          exact Subtype.ext <| (TopPair.interPairMap_fst_apply f hMapsU hMapsC (eUV.symm v)).trans
            (congrArg Subtype.val (eUV.apply_symm_apply v)) }
    exact (TopPair.singularHomologyMapIso M_Z isoUV N).isIso_hom
  have _ := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset M_Z (X := X)
    hUopen isClosed_singleton (singleton_subset_iff.2 hz₀U) N
  have _ := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset M_Z (X := Y)
    hVopen isClosed_singleton (singleton_subset_iff.2 (hMapsU hz₀U)) N
  have hIsoRel : IsIso (TopPair.singularHomologyMap sM M_Z N) := by
    have hsq := congrArg (TopPair.singularHomologyMap · M_Z N)
      (TopPair.interPairMap_comp_excisionMap (X := X) (Y := Y) f hMapsU hMapsC)
    rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hsq
    have _ : IsIso (TopPair.singularHomologyMap eM M_Z N ≫
        TopPair.singularHomologyMap sM M_Z N) := hsq ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap eM M_Z N) _
  exact ⟨hMapsC, hIsoRel⟩

private abbrev prodSpheresFam (p q : ℕ) : Bool → Type :=
  Bool.rec (MooreSphere (p + 1)) (MooreSphere (q + 1))

private instance instTopProdSpheresFam (p q : ℕ) (b : Bool) :
    TopologicalSpace (prodSpheresFam p q b) :=
  Bool.rec inferInstance inferInstance b

private abbrev prodSpheresPt (p q : ℕ) : ∀ b, prodSpheresFam p q b :=
  Bool.rec (sphereNorthPole (p + 1)) (sphereNorthPole (q + 1))

private def prodSpheresWedgeMap (p q : ℕ) :
    C(WedgeSum (prodSpheresPt p q), prodSpheresWedge p q) :=
  WedgeSum.lift (x := prodSpheresPt p q)
    (Bool.rec ⟨fun a ↦ ⟨(a, sphereNorthPole (q + 1)), Or.inr ⟨trivial, rfl⟩⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩
      ⟨fun b ↦ ⟨(sphereNorthPole (p + 1), b), Or.inl ⟨rfl, trivial⟩⟩,
        (continuous_const.prodMk continuous_id).subtype_mk _⟩)
    ⟨(sphereNorthPole (p + 1), sphereNorthPole (q + 1)), Or.inl ⟨rfl, trivial⟩⟩
    (Bool.rec rfl rfl)

private def prodSpheresWedgeHomeo (p q : ℕ) :
    WedgeSum (prodSpheresPt p q) ≃ₜ prodSpheresWedge p q := by
  let P := p + 1
  let Q := q + 1
  let W := prodSpheresWedge p q
  let pt := prodSpheresPt p q
  let toWedge := prodSpheresWedgeMap p q
  have htoWedge_bij : Function.Bijective toWedge := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      induction u using WedgeSum.ind with
      | base =>
        induction v using WedgeSum.ind with
        | base => rfl
        | incl j y =>
          cases j <;> simp only [toWedge, prodSpheresWedgeMap, WedgeSum.lift_base,
            WedgeSum.lift_incl, ContinuousMap.coe_mk] at huv
          · have h1 : sphereNorthPole P = y := congrArg (fun w : W ↦ w.1.1) huv
            exact h1 ▸ (WedgeSum.incl_apply_self (x := pt) false).symm
          · have h2 : sphereNorthPole Q = y := congrArg (fun w : W ↦ w.1.2) huv
            exact h2 ▸ (WedgeSum.incl_apply_self (x := pt) true).symm
      | incl i x =>
        induction v using WedgeSum.ind with
        | base =>
          cases i <;> simp only [toWedge, prodSpheresWedgeMap, WedgeSum.lift_base,
            WedgeSum.lift_incl, ContinuousMap.coe_mk] at huv
          · have h1 : x = sphereNorthPole P := congrArg (fun w : W ↦ w.1.1) huv
            exact h1 ▸ WedgeSum.incl_apply_self (x := pt) false
          · have h2 : x = sphereNorthPole Q := congrArg (fun w : W ↦ w.1.2) huv
            exact h2 ▸ WedgeSum.incl_apply_self (x := pt) true
        | incl j y =>
          cases i <;> cases j <;> simp only [toWedge, prodSpheresWedgeMap, WedgeSum.lift_incl,
            ContinuousMap.coe_mk] at huv
          · exact congrArg (WedgeSum.incl pt false) (congrArg (fun w : W ↦ w.1.1) huv)
          · have h1 : x = sphereNorthPole P := congrArg (fun w : W ↦ w.1.1) huv
            have h2 : sphereNorthPole Q = y := congrArg (fun w : W ↦ w.1.2) huv
            exact h1 ▸ h2 ▸ (WedgeSum.incl_apply_self (x := pt) false).trans
              (WedgeSum.incl_apply_self (x := pt) true).symm
          · have h1 : sphereNorthPole P = y := congrArg (fun w : W ↦ w.1.1) huv
            have h2 : x = sphereNorthPole Q := congrArg (fun w : W ↦ w.1.2) huv
            exact h1 ▸ h2 ▸ (WedgeSum.incl_apply_self (x := pt) true).trans
              (WedgeSum.incl_apply_self (x := pt) false).symm
          · exact congrArg (WedgeSum.incl pt true) (congrArg (fun w : W ↦ w.1.2) huv)
    · rintro ⟨⟨a, b⟩, ⟨h1, -⟩ | ⟨-, h2⟩⟩
      · exact ⟨WedgeSum.incl pt true b, Subtype.ext <| Prod.ext
          (by simpa [toWedge, prodSpheresWedgeMap, pt] using (mem_singleton_iff.1 h1).symm)
          (by simp [toWedge, prodSpheresWedgeMap, pt])⟩
      · exact ⟨WedgeSum.incl pt false a, Subtype.ext <| Prod.ext
          (by simp [toWedge, prodSpheresWedgeMap, pt])
          (by simpa [toWedge, prodSpheresWedgeMap, pt] using (mem_singleton_iff.1 h2).symm)⟩
  have _ : CompactSpace (WedgeSum pt) := by
    have _ : ∀ b, CompactSpace (prodSpheresFam p q b) := Bool.rec inferInstance inferInstance
    infer_instance
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toWedge htoWedge_bij)
    toWedge.continuous

private lemma prodSpheresWedgeHomeo_incl_false (p q : ℕ) (a : MooreSphere (p + 1)) :
    (prodSpheresWedgeHomeo p q (WedgeSum.incl (prodSpheresPt p q) false a)).1 =
      (a, sphereNorthPole (q + 1)) := by
  change (prodSpheresWedgeMap p q (WedgeSum.incl (prodSpheresPt p q) false a)).1 = _
  simp [prodSpheresWedgeMap]

private lemma prodSpheresWedgeHomeo_incl_true (p q : ℕ) (b : MooreSphere (q + 1)) :
    (prodSpheresWedgeHomeo p q (WedgeSum.incl (prodSpheresPt p q) true b)).1 =
      (sphereNorthPole (p + 1), b) := by
  change (prodSpheresWedgeMap p q (WedgeSum.incl (prodSpheresPt p q) true b)).1 = _
  simp [prodSpheresWedgeMap]

private def prodSpheresWedgeHomologyIso (p q k : ℕ) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj
        (TopCat.of (WedgeSum (prodSpheresPt p q))) ≅
      ∐ fun b ↦ (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj
        (TopCat.of (prodSpheresFam p q b)) :=
  WedgeSum.reducedSingularHomologyIso (prodSpheresPt p q) (ModuleCat.of ℤ ℤ)
    (Bool.rec isClosed_singleton isClosed_singleton)
    (Bool.rec (sphereOpenHemisphere p) (sphereOpenHemisphere q))
    (Bool.rec (isOpen_sphereOpenHemisphere p) (isOpen_sphereOpenHemisphere q))
    (Bool.rec (northPole_mem_sphereOpenHemisphere p) (northPole_mem_sphereOpenHemisphere q))
    (Bool.rec (sphereOpenHemisphere_contractible p) (sphereOpenHemisphere_contractible q)) k

private lemma isZero_prodSpheres_wedge_top (p q : ℕ) :
    IsZero ((singH (ModuleCat.of ℤ ℤ) (p + 1 + (q + 1))).obj
      (TopCat.of (WedgeSum (prodSpheresPt p q)))) := by
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let N := p + 1 + (q + 1)
  have hRedN : IsZero ((reducedSingularHomologyFunctor M_Z N).obj
      (TopCat.of (WedgeSum (prodSpheresPt p q)))) := by
    refine IsZero.of_iso ?_ (prodSpheresWedgeHomologyIso p q N)
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro b
    cases b
    · exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne M_Z (n := p + 1) (by simp)
        (by
          dsimp only [N]
          omega)).eq_of_src _ _
    · exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne M_Z (n := q + 1) (by simp)
        (by
          dsimp only [N]
          omega)).eq_of_src _ _
  have hEqN : N = (p + q + 1) + 1 := by omega
  change IsZero ((singH M_Z N).obj _)
  rw [hEqN]
  exact (hEqN ▸ hRedN).of_iso ((reducedSingularHomologySuccIso M_Z (p + q + 1)).app _).symm

private lemma mono_prodSpheres_wedge_prev (p q : ℕ) :
    let X := TopCat.of (MooreSphere (p + 1) × MooreSphere (q + 1))
    let jW : TopCat.of (WedgeSum (prodSpheresPt p q)) ⟶ X :=
      TopCat.ofHom (toCMap (prodSpheresWedgeHomeo p q)) ≫
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    Mono ((singH (ModuleCat.of ℤ ℤ) (p + q + 1)).map jW) := by
  intro X jW
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let pt := prodSpheresPt p q
  let isoR := reducedSingularHomologySuccIso M_Z (p + q)
  have hRedMono : Mono ((reducedSingularHomologyFunctor M_Z (p + q + 1)).map jW) := by
    let Red := reducedSingularHomologyFunctor M_Z (p + q + 1)
    let rP : X ⟶ TopCat.of (prodSpheresFam p q false) := TopCat.ofHom ContinuousMap.fst
    let rQ : X ⟶ TopCat.of (prodSpheresFam p q true) := TopCat.ofHom ContinuousMap.snd
    let desc : Red.obj X ⟶ ∐ fun b ↦ Red.obj (TopCat.of (prodSpheresFam p q b)) :=
      Red.map rP ≫ Sigma.ι (fun b ↦ Red.obj (TopCat.of (prodSpheresFam p q b))) false +
      Red.map rQ ≫ Sigma.ι (fun b ↦ Red.obj (TopCat.of (prodSpheresFam p q b))) true
    have hconst0 : ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (b₀ : B),
        Red.map (TopCat.ofHom (ContinuousMap.const A b₀)) = 0 := fun A B _ _ b₀ ↦ by
      have hc : TopCat.ofHom (ContinuousMap.const A b₀) =
          TopCat.ofHom (ContinuousMap.const A PUnit.unit) ≫
            TopCat.ofHom (ContinuousMap.const PUnit b₀) := rfl
      have hz : Red.map (TopCat.ofHom (ContinuousMap.const A PUnit.unit)) = 0 :=
        (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M_Z (TopCat.of PUnit)
          (p + q + 1)).eq_of_tgt _ 0
      rw [hc, Functor.map_comp, hz, zero_comp]
    have hleft : Red.map jW ≫ desc = (prodSpheresWedgeHomologyIso p q (p + q + 1)).hom := by
      rw [← cancel_epi (prodSpheresWedgeHomologyIso p q (p + q + 1)).inv, Iso.inv_hom_id]
      dsimp only [prodSpheresWedgeHomologyIso]
      rw [WedgeSum.reducedSingularHomologyIso_inv]
      apply Sigma.hom_ext
      intro b
      simp only [desc, Red, M_Z, Preadditive.comp_add, ← Category.assoc, Sigma.ι_comp_desc,
        Category.comp_id]
      cases b
      · have h1 : TopCat.ofHom (WedgeSum.incl pt false) ≫ jW ≫ rP = 𝟙 _ :=
          TopCat.ext fun a ↦ congrArg Prod.fst (prodSpheresWedgeHomeo_incl_false p q a)
        have h2 : TopCat.ofHom (WedgeSum.incl pt false) ≫ jW ≫ rQ =
            TopCat.ofHom (ContinuousMap.const (prodSpheresFam p q false) (pt true)) :=
          TopCat.ext fun a ↦ congrArg Prod.snd (prodSpheresWedgeHomeo_incl_false p q a)
        rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, h1,
          CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, Category.assoc, h2,
          hconst0, zero_comp, add_zero]
      · have h1 : TopCat.ofHom (WedgeSum.incl pt true) ≫ jW ≫ rP =
            TopCat.ofHom (ContinuousMap.const (prodSpheresFam p q true) (pt false)) :=
          TopCat.ext fun b ↦ congrArg Prod.fst (prodSpheresWedgeHomeo_incl_true p q b)
        have h2 : TopCat.ofHom (WedgeSum.incl pt true) ≫ jW ≫ rQ = 𝟙 _ :=
          TopCat.ext fun b ↦ congrArg Prod.snd (prodSpheresWedgeHomeo_incl_true p q b)
        rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, h1, hconst0, zero_comp,
          zero_add, ← Functor.map_comp, Category.assoc, h2, CategoryTheory.Functor.map_id,
          Category.id_comp]
    have _ : Mono (Red.map jW ≫ desc) := by
      rw [hleft]
      infer_instance
    exact mono_of_mono (Red.map jW) desc
  have hnat := isoR.inv.naturality jW
  have _ : Mono ((singH M_Z (p + q + 1)).map jW ≫ isoR.inv.app X) := by
    change Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q + 1)).obj M_Z).map jW ≫
      isoR.inv.app X)
    rw [hnat]
    exact mono_comp _ _
  exact mono_of_mono ((singH M_Z (p + q + 1)).map jW) (isoR.inv.app X)

private lemma isIso_prodSpheres_compl_center_pi (p q : ℕ) :
    let X := TopCat.of (MooreSphere (p + 1) × MooreSphere (q + 1))
    let PX := TopPair.ofSubset (X := X) ({prodSpheresCenter p q}ᶜ : Set X)
    IsIso (PX.singularHomologyπ (ModuleCat.of ℤ ℤ) (p + 1 + (q + 1))) := by
  let N := p + 1 + (q + 1)
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let X := TopCat.of (MooreSphere (p + 1) × MooreSphere (q + 1))
  let W := prodSpheresWedge p q
  let PX := TopPair.ofSubset (X := X) ({prodSpheresCenter p q}ᶜ : Set X)
  obtain ⟨rW, hrL, hrR⟩ := wedge_homotopyEquiv_compl_center p q
  let inclWC : C(W, PX.snd) :=
    ⟨fun u ↦ ⟨u.1, fun h ↦ prodSpheresCenter_not_mem_wedge p q
        (mem_singleton_iff.1 h ▸ u.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let eWC : ContinuousMap.HomotopyEquiv W PX.snd := ⟨inclWC, rW, hrL, hrR⟩
  let eAll := (prodSpheresWedgeHomeo p q).toHomotopyEquiv.trans eWC
  have hZeroW : IsZero ((singH M_Z N).obj PX.snd) :=
    (isZero_prodSpheres_wedge_top p q).of_iso (eAll.singularHomologyIso M_Z N).symm
  have hMonoPrev : Mono ((singH M_Z (p + q + 1)).map PX.map) := by
    let jW : TopCat.of (WedgeSum (prodSpheresPt p q)) ⟶ X :=
      TopCat.ofHom (toCMap (prodSpheresWedgeHomeo p q)) ≫
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hMonoJ : Mono ((singH M_Z (p + q + 1)).map jW) := mono_prodSpheres_wedge_prev p q
    have hjW : (singH M_Z (p + q + 1)).map jW =
        (eAll.singularHomologyIso M_Z (p + q + 1)).hom ≫
          (singH M_Z (p + q + 1)).map PX.map := by
      rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, ← Functor.map_comp]
      rfl
    have _ : Mono ((eAll.singularHomologyIso M_Z (p + q + 1)).hom ≫
        (singH M_Z (p + q + 1)).map PX.map) := hjW ▸ hMonoJ
    have hcomp : Mono ((eAll.singularHomologyIso M_Z (p + q + 1)).inv ≫
        ((eAll.singularHomologyIso M_Z (p + q + 1)).hom ≫
          (singH M_Z (p + q + 1)).map PX.map)) := mono_comp _ _
    rwa [Iso.inv_hom_id_assoc] at hcomp
  have hExSpace := PX.singularHomology_exact_space M_Z N
  have hExRel := PX.singularHomology_exact_relative M_Z N (p + q + 1) (by omega)
  have _ : Mono (PX.singularHomologyπ M_Z N) := hExSpace.mono_g (hZeroW.eq_of_src _ _)
  have _ : Mono (SSet.homologyMap (TopCat.toSSet.map PX.map) M_Z (p + q + 1)) := hMonoPrev
  have hδ0 : PX.singularHomologyδ M_Z N (p + q + 1) (by omega) = 0 :=
    (cancel_mono (SSet.homologyMap (TopCat.toSSet.map PX.map) M_Z (p + q + 1))).1
      ((PX.singularHomologyδ_comp M_Z N (p + q + 1) (by omega)).trans zero_comp.symm)
  have _ : Epi (PX.singularHomologyπ M_Z N) := hExRel.epi_f hδ0
  exact isIso_of_mono_of_epi _

/-- **Top Integral Homology Isomorphism of `sphereSmashMap`**
(`\label{thm:sct-ssc-sphere-cross}`): for all `p, q : ℕ`, `sphereSmashMap p q` induces an
isomorphism on `H_{p+q+2}(·; ℤ)`. -/
theorem isIso_singularHomology_sphereSmashMap (p q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q + 1))).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (sphereSmashMap p q))) := by
  let N := p + 1 + (q + 1)
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let X := TopCat.of (MooreSphere (p + 1) × MooreSphere (q + 1))
  let Y := TopCat.of (MooreSphere N)
  let f : X ⟶ Y := TopCat.ofHom (sphereSmashMap p q)
  obtain ⟨hMapsC, hIsoRel⟩ := isIso_sphereSmashMap_rel p q
  let sM := TopPair.ofSubsetMap (X := X) (Y := Y) f hMapsC
  let PX := TopPair.ofSubset (X := X) ({prodSpheresCenter p q}ᶜ : Set X)
  let PY := TopPair.ofSubset (X := Y) ({sphereSmashMap p q (prodSpheresCenter p q)}ᶜ : Set Y)
  have hπX : IsIso (PX.singularHomologyπ M_Z N) := isIso_prodSpheres_compl_center_pi p q
  have _ : ContractibleSpace PY.snd := contractibleSpace_sphere_compl_singleton _
  have hπY : IsIso (PY.singularHomologyπ M_Z N) :=
    (show N = (p + q + 1) + 1 by omega) ▸
      TopPair.isIso_singularHomologyπ_of_contractibleSpace PY M_Z (p + q + 1)
  have hnat := TopPair.singularHomologyπ_naturality sM M_Z N
  rw [TopPair.ofSubsetMap_fst] at hnat
  have hcomp : IsIso (SSet.homologyMap (TopCat.toSSet.map f) M_Z N ≫
      PY.singularHomologyπ M_Z N) := hnat.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ hπX hIsoRel
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (SSet.homologyMap (TopCat.toSSet.map f) M_Z N) (PY.singularHomologyπ M_Z N) hπY hcomp

private lemma projective_sphere_intHomology (d k : ℕ) :
    Projective ((singH (ModuleCat.of ℤ ℤ) k).obj (TopCat.of (MooreSphere (d + 1)))) := by
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  have hProjZ : Projective M_Z :=
    ⟨fun {E X} f e _ ↦ by
      obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective e).1 inferInstance (f.hom 1)
      refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ E y),
        ModuleCat.hom_ext <| LinearMap.ext_ring ?_⟩
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearMap.toSpanSingleton_apply]
      exact (congrArg e.hom (@one_smul ℤ E _ DistribMulAction.toMulAction y)).trans hy⟩
  let S := TopCat.of (MooreSphere (d + 1))
  cases k with
  | zero =>
    have hZ0 : IsZero ((reducedSingularHomologyFunctor M_Z 0).obj S) :=
      isZero_reducedSingularHomologyFunctor_sphere_of_ne M_Z (n := d + 1) (by simp) (by omega)
    let eBip : ((reducedSingularHomologyFunctor M_Z 0).obj S) ⊞ M_Z ≅ M_Z :=
      { hom := biprod.snd, inv := biprod.inr,
        hom_inv_id := by
          apply biprod.hom_ext'
          · exact hZ0.eq_of_src _ _
          · simp
        inv_hom_id := by simp }
    exact Projective.of_iso
      ((singularHomology₀SplitIso M_Z (sphereNorthPole (d + 1))).trans eBip).symm hProjZ
  | succ k' =>
    by_cases hkd : k' = d
    · subst hkd
      have _ := isIso_hurewicz_sphereGenLoop k' M_Z
      exact Projective.of_iso (asIso (GenLoop.hurewicz M_Z (sphereGenLoop (k' + 1)))) hProjZ
    · have hZk : IsZero ((singH M_Z (k' + 1)).obj S) :=
        (isZero_reducedSingularHomologyFunctor_sphere_of_ne M_Z (n := d + 1) (by simp)
          (by omega)).of_iso ((reducedSingularHomologySuccIso M_Z k').app S).symm
      exact ⟨fun f _ _ ↦ ⟨0, hZk.eq_of_src _ _⟩⟩

private lemma isIso_singularHomologyCross_spheres (p q : ℕ) :
    IsIso (TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
      (TopCat.of (MooreSphere (p + 1))) (TopCat.of (MooreSphere (q + 1)))
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (p + 1) (q + 1) (p + 1 + (q + 1)) rfl) := by
  let P := p + 1
  let Q := q + 1
  let N := P + Q
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let SX := TopCat.of (MooreSphere P)
  let SY := TopCat.of (MooreSphere Q)
  have _ : ∀ k, Projective ((singH M_Z k).obj SX) := fun k ↦ projective_sphere_intHomology p k
  have _ : ∀ k, Projective ((singH M_Z k).obj SY) := fun k ↦ projective_sphere_intHomology q k
  have _ : IsIso (TopCat.singularHomologyKunneth SX SY M_Z M_Z N) :=
    TopCat.isIso_singularHomologyKunneth_of_projective_homology SX SY M_Z M_Z N
  let F : ℕ → ModuleCat.{0} ℤ := fun a ↦ (singH M_Z a).obj SX
  let G : ℕ → ModuleCat.{0} ℤ := fun b ↦ (singH M_Z b).obj SY
  have hZeroOther : ∀ (a b : ℕ) (h : a + b = N), (a, b) ≠ (P, Q) → IsZero (F a ⊗ G b) := by
    intro a b hab hne
    by_cases ha0 : a = 0
    · subst ha0
      have hb : b = N := by omega
      subst hb
      have hz : IsZero (G N) := by
        have hEq : N = (p + q + 1) + 1 := by omega
        rw [hEq]
        exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne M_Z (n := Q) (by simp)
          (by omega)).of_iso ((reducedSingularHomologySuccIso M_Z (p + q + 1)).app SY).symm
      rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hz.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.whiskerLeft_zero]
    · by_cases haP : a = P
      · subst haP
        have hbQ : b = Q := by
          dsimp only [N] at hab
          omega
        exact absurd (Prod.ext (rfl : P = P) hbQ) hne
      · have hz : IsZero (F a) := by
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          have hne' : a' + 1 ≠ P := haP
          exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne M_Z (n := P) (by simp)
            (by omega)).of_iso ((reducedSingularHomologySuccIso M_Z a').app SX).symm
        rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hz.eq_of_src (𝟙 _) 0,
          MonoidalPreadditive.zero_whiskerRight]
  let ιPQ := GradedObject.Monoidal.ιTensorObj F G P Q N rfl
  have _ : IsIso ιPQ := by
    let projPQ : GradedObject.Monoidal.tensorObj F G N ⟶ F P ⊗ G Q :=
      GradedObject.Monoidal.tensorObjDesc fun a b h ↦
        if hEq : a = P ∧ b = Q then eqToHom (by rw [hEq.1, hEq.2]) else 0
    refine ⟨projPQ, ?_, ?_⟩
    · simp only [ιPQ, projPQ, GradedObject.Monoidal.ι_tensorObjDesc]
      simp
    · refine GradedObject.Monoidal.tensorObj_ext _ _ fun a b h ↦ ?_
      by_cases hEq : a = P ∧ b = Q
      · rcases hEq with ⟨rfl, rfl⟩
        simp [ιPQ, projPQ]
      · have hz := hZeroOther a b h (fun hp ↦ hEq ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
        exact hz.eq_of_src _ _
  rw [← TopCat.ι_singularHomologyKunneth SX SY M_Z M_Z N P Q rfl]
  exact IsIso.comp_isIso

private lemma isIso_hurewicz_sphereGenLoop_add (p q : ℕ) (M : ModuleCat.{0} ℤ) :
    IsIso (GenLoop.hurewicz M (sphereGenLoop (p + 1 + (q + 1)))) := by
  have h : ∀ (n m : ℕ), n = m → IsIso (GenLoop.hurewicz M (sphereGenLoop (n + 1))) →
      IsIso (GenLoop.hurewicz M (sphereGenLoop (m + 1))) := by
    rintro n _ rfl h
    exact h
  exact h (p + q + 1) (p + 1 + q) (by omega) (isIso_hurewicz_sphereGenLoop (p + q + 1) M)

/-- **Integral Sphere Cross-Product Fundamental-Class Law** (`\label{thm:sct-ssc-sphere-cross}`):
for every `p, q : ℕ`, `(sphereSmashMap p q)_* ([S^{p+1}] × [S^{q+1}]) = ε • [S^{p+q+2}]` in
`H_{p+q+2}(S^{p+q+2}; ℤ)` for a unit `ε ∈ {1, -1}`. -/
theorem sphereSmashMap_cross_eq_sign_smul (p q : ℕ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q + 1))).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (sphereSmashMap p q))).hom
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
            (TopCat.of (MooreSphere (p + 1))) (TopCat.of (MooreSphere (q + 1)))
            (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (p + 1) (q + 1) (p + 1 + (q + 1)) rfl ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q + 1))).map
            (λ_ (ModuleCat.of ℤ ℤ)).hom).app
            (TopCat.of (MooreSphere (p + 1)) ⊗ TopCat.of (MooreSphere (q + 1)))).hom
          ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (p + 1))).hom 1 ⊗ₜ[ℤ]
           (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (q + 1))).hom 1)) =
        ε • ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ)
          (sphereGenLoop (p + 1 + (q + 1)))).hom 1) := by
  let P := p + 1
  let Q := q + 1
  let N := P + Q
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let hP := GenLoop.hurewicz M_Z (sphereGenLoop P)
  let hQ := GenLoop.hurewicz M_Z (sphereGenLoop Q)
  let hN := GenLoop.hurewicz M_Z (sphereGenLoop N)
  have _ : IsIso hP := isIso_hurewicz_sphereGenLoop p M_Z
  have _ : IsIso hQ := isIso_hurewicz_sphereGenLoop q M_Z
  have _ : IsIso hN := isIso_hurewicz_sphereGenLoop_add p q M_Z
  have _ : IsIso (hP ⊗ₘ hQ) := inferInstance
  let fCross := TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
    (TopCat.of (MooreSphere P)) (TopCat.of (MooreSphere Q)) M_Z M_Z P Q N rfl
  let fUnit := ((singularHomologyFunctor (ModuleCat.{0} ℤ) N).map (λ_ M_Z).hom).app
    (TopCat.of (MooreSphere P) ⊗ TopCat.of (MooreSphere Q))
  let fSmash : ((singularHomologyFunctor (ModuleCat.{0} ℤ) N).obj M_Z).obj
      (TopCat.of (MooreSphere P) ⊗ TopCat.of (MooreSphere Q)) ⟶
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) N).obj M_Z).obj (TopCat.of (MooreSphere N)) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) N).obj M_Z).map (TopCat.ofHom (sphereSmashMap p q))
  have _ : IsIso fCross := isIso_singularHomologyCross_spheres p q
  have _ : IsIso fSmash := isIso_singularHomology_sphereSmashMap p q
  have _ : IsIso fUnit :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) N).mapIso (λ_ M_Z)).app _ |>.isIso_hom
  let g1 : M_Z ⟶ _ := (λ_ M_Z).inv ≫ (hP ⊗ₘ hQ)
  let g2 : _ ⟶ _ := fCross ≫ fUnit
  let g3 : _ ⟶ M_Z := fSmash ≫ inv hN
  have _ : IsIso g1 := IsIso.comp_isIso
  have _ : IsIso g2 := IsIso.comp_isIso
  have _ : IsIso g3 := IsIso.comp_isIso
  let Φ : M_Z ⟶ M_Z := g1 ≫ g2 ≫ g3
  have _ : IsIso (g2 ≫ g3) := IsIso.comp_isIso
  have _ : IsIso Φ := IsIso.comp_isIso
  let ε : ℤ := Φ.hom 1
  let δ : ℤ := (inv Φ).hom 1
  have hεδ : ε * δ = 1 := by
    have h1 : (Φ ≫ inv Φ).hom 1 = 1 := by
      rw [IsIso.hom_inv_id]
      rfl
    have h2 : (inv Φ).hom ε = ε * δ := by
      simpa [zsmul_eq_mul, mul_one] using map_zsmul (inv Φ).hom ε (1 : ℤ)
    exact h2.symm.trans h1
  refine ⟨ε, Int.eq_one_or_neg_one_of_mul_eq_one hεδ, ?_⟩
  have hEval : hN.hom ε = fSmash.hom (g2.hom (hP.hom 1 ⊗ₜ[ℤ] hQ.hom 1)) := by
    have hcomp : Φ ≫ hN = (g1 ≫ g2) ≫ fSmash := by
      dsimp only [Φ, g1, g3]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h1 := congrArg (fun ψ ↦ ψ.hom (1 : ℤ)) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1.trans (by
      change fSmash.hom (g2.hom ((hP ⊗ₘ hQ).hom ((λ_ M_Z).inv.hom 1))) = _
      rw [show (λ_ M_Z).inv.hom (1 : ℤ) = (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) from rfl,
        ModuleCat.MonoidalCategory.tensorHom_tmul])
  have hm := map_zsmul hN.hom ε (1 : ℤ)
  rw [zsmul_eq_mul, mul_one] at hm
  exact hEval.symm.trans hm

/-- The exact sign `ε_{p,q} ∈ {1, -1}` in `(sphereSmashMap p q)_* ([S^{p+1}] × [S^{q+1}]) =
ε_{p,q} • [S^{p+q+2}]` (`\label{thm:sct-ssc-sphere-cross}`). -/
def sphereSmashSign (p q : ℕ) : ℤ :=
  (sphereSmashMap_cross_eq_sign_smul p q).choose

theorem sphereSmashSign_eq_one_or_neg_one (p q : ℕ) :
    sphereSmashSign p q = 1 ∨ sphereSmashSign p q = -1 :=
  (sphereSmashMap_cross_eq_sign_smul p q).choose_spec.1

theorem sphereSmashMap_cross_eq_sphereSmashSign (p q : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q + 1))).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (sphereSmashMap p q))).hom
      ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
          (TopCat.of (MooreSphere (p + 1))) (TopCat.of (MooreSphere (q + 1)))
          (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (p + 1) (q + 1) (p + 1 + (q + 1)) rfl ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q + 1))).map
          (λ_ (ModuleCat.of ℤ ℤ)).hom).app
          (TopCat.of (MooreSphere (p + 1)) ⊗ TopCat.of (MooreSphere (q + 1)))).hom
        ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (p + 1))).hom 1 ⊗ₜ[ℤ]
         (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (q + 1))).hom 1)) =
      sphereSmashSign p q • ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ)
        (sphereGenLoop (p + 1 + (q + 1)))).hom 1) :=
  (sphereSmashMap_cross_eq_sign_smul p q).choose_spec.2

end CrossProductSignLaw

/-! ### 3. Moore Higher Homology Vanishing and Cofiber Pinch Isomorphisms -/

section CofiberPinchIsomorphisms

/-- **Higher Homology Vanishing for Moore Cones** (`\label{thm:sct-cc-moore-vanish}`):
for every `k, d, q : ℕ` with `k + 3 ≤ q` and every coefficient module `M`,
`H_q(MooreCone k d; M) = 0`. -/
theorem isZero_singularHomology_mooreCone_above (M : ModuleCat.{0} ℤ) (k d q : ℕ) (hq : k + 3 ≤ q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj M).obj
      (TopCat.of (MooreCone k d))) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  let f := sphereDegreeMap k d
  let hS := hasHomotopyExtensionProperty_singleton_sphere (k + 1) (sphereNorthPole (k + 1))
  let e := mappingConeToReducedHomotopyEquiv f (sphereDegreeMap_northPole k d) hS hS
  have hS1 : IsZero ((singH M (q' + 1)).obj (TopCat.of (MooreSphere (k + 1)))) :=
    (isZero_reducedSingularHomologyFunctor_sphere_of_ne M (n := k + 1) (by simp)
      (by omega)).of_iso ((reducedSingularHomologySuccIso M q').app _).symm
  have hS0 : IsZero ((singH M q').obj (TopCat.of (MooreSphere (k + 1)))) := by
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne M (n := k + 1) (by simp)
      (by omega)).of_iso ((reducedSingularHomologySuccIso M q'').app _).symm
  have hZeroConeRed : IsZero ((reducedSingularHomologyFunctor M (q' + 1)).obj
      (TopCat.of (MappingCone f))) := by
    have _ := (mappingCone_exact_cone f M q').mono_g (hS1.eq_of_src _ _)
    have hδ0 : mappingConeδ f M q' = 0 := hS0.eq_of_tgt _ _
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (mappingConeδ f M q'), Category.id_comp, zero_comp,
      hδ0]
  exact (hZeroConeRed.of_iso ((reducedSingularHomologySuccIso M q').app _).symm).of_iso
    (e.singularHomologyIso M (q' + 1)).symm

/-- **Cofiber Pinch Isomorphism When `H_{n+1}(g; M) = 0`** (`\label{thm:sct-cc-pinch-zero}`):
if `g : C(W, Z)` (`hg : g w₀ = z₀`) induces `0` on `H_{n+1}(·; M)` and `H_{n+2}(Z; M) = 0`, then
`ReducedMappingCone.pinch g hg` induces an isomorphism on `H_{n+2}(·; M)`. -/
theorem isIso_singularHomology_pinch_of_map_zero (M : ModuleCat.{0} ℤ)
    {W Z : Type} [TopologicalSpace W] [T2Space W]
    [TopologicalSpace Z] [T2Space Z] {w₀ : W} {z₀ : Z}
    (g : C(W, Z)) (hg : g w₀ = z₀)
    (hW : HasHomotopyExtensionProperty ({w₀} : Set W))
    (hZ : HasHomotopyExtensionProperty ({z₀} : Set Z)) (n : ℕ)
    (hg_zero : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj M).map (TopCat.ofHom g) = 0)
    (hZzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj M).obj
      (TopCat.of Z))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj M).map
      (TopCat.ofHom (ReducedMappingCone.pinch g hg))) := by
  let cP : C(W, PUnit.{1}) := ContinuousMap.const W PUnit.unit
  let cZ : C(Z, PUnit.{1}) := ContinuousMap.const Z PUnit.unit
  let hcP : cP w₀ = PUnit.unit := ContinuousMap.const_apply PUnit.unit w₀
  have hcomm : cZ.comp g = cP.comp (ContinuousMap.id W) := ContinuousMap.ext fun _ ↦ rfl
  let mMap : C(MappingCone g, MappingCone cP) := MappingCone.map g cP (.id W) cZ hcomm
  have hIsoδg : IsIso (mappingConeδ g M (n + 1)) :=
    have _ := (mappingCone_exact_cone g M (n + 1)).mono_g (hZzero.eq_of_src _ _)
    have _ := (mappingCone_exact_source g M (n + 1)).epi_f hg_zero
    isIso_of_mono_of_epi _
  have hIsoδc : IsIso (mappingConeδ cP M (n + 1)) := by
    have hP2 : IsZero ((singH M (n + 2)).obj (TopCat.of PUnit)) :=
      (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M
        (TopCat.of PUnit) (n + 2)).of_iso ((reducedSingularHomologySuccIso M (n + 1)).app _).symm
    have hP1 : IsZero ((singH M (n + 1)).obj (TopCat.of PUnit)) :=
      (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M
        (TopCat.of PUnit) (n + 1)).of_iso ((reducedSingularHomologySuccIso M n).app _).symm
    have _ := (mappingCone_exact_cone cP M (n + 1)).mono_g (hP2.eq_of_src _ _)
    have _ := (mappingCone_exact_source cP M (n + 1)).epi_f (hP1.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have hIsoMapRed : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map (TopCat.ofHom mMap)) := by
    have hnat := mappingConeδ_naturality g M hcomm (n + 1)
    rw [show (singH M (n + 1)).map (TopCat.ofHom (ContinuousMap.id W)) = 𝟙 _ from
      CategoryTheory.Functor.map_id _ _, Category.comp_id] at hnat
    have : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map (TopCat.ofHom mMap) ≫
        mappingConeδ cP M (n + 1)) := by
      rw [← hnat]
      exact hIsoδg
    exact IsIso.of_isIso_comp_right _ (mappingConeδ cP M (n + 1))
  have hIsoMap : IsIso ((singH M (n + 2)).map (TopCat.ofHom mMap)) := by
    have _ : IsIso ((reducedSingularHomologySuccIso M (n + 1)).hom.app _ ≫
        (singH M (n + 2)).map (TopCat.ofHom mMap)) :=
      ((reducedSingularHomologySuccIso M (n + 1)).hom.naturality (TopCat.ofHom mMap)).symm ▸
        IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left ((reducedSingularHomologySuccIso M (n + 1)).hom.app _) _
  have hsq : (ReducedMappingCone.pinch g hg).comp (mappingConeToReducedMap g hg) =
      ((toCMap (reducedMappingConeConstHomeoRedSusp w₀)).comp
        (mappingConeToReducedMap cP hcP)).comp mMap := by
    let baseC : C(PUnit.{1}, ReducedSuspension W w₀) :=
      ⟨fun _ ↦ ReducedSuspension.basepoint w₀, continuous_const⟩
    refine MappingCone.hom_ext ?_ (fun p ↦ ?_) (fun y ↦ ?_)
    · simp only [ContinuousMap.comp_apply, mappingConeToReducedMap_apex, toCMap,
        ReducedMappingCone.pinch_basepoint, mMap, MappingCone.map_apex, ContinuousMap.coe_mk]
      exact (ReducedMappingCone.lift_basepoint (hf := hcP) (ReducedSuspension.mk w₀)
        baseC _ _ _).symm
    · simp only [ContinuousMap.comp_apply, mappingConeToReducedMap_mkCyl, toCMap,
        ReducedMappingCone.pinch_mkCyl, mMap, MappingCone.map_mkCyl, ContinuousMap.id_apply,
        ContinuousMap.coe_mk]
      exact (ReducedMappingCone.lift_mkCyl (hf := hcP) (ReducedSuspension.mk w₀) baseC _ _ _ p).symm
    · simp only [ContinuousMap.comp_apply, mappingConeToReducedMap_mkBase, toCMap,
        ReducedMappingCone.pinch_mkBase, mMap, MappingCone.map_mkBase, ContinuousMap.coe_mk]
      exact (ReducedMappingCone.lift_mkBase (hf := hcP) (ReducedSuspension.mk w₀) baseC _ _ _
        (cZ y)).symm
  have hIsoEG : IsIso ((singH M (n + 2)).map (TopCat.ofHom (mappingConeToReducedMap g hg))) := by
    simpa only [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
      mappingConeToReducedHomotopyEquiv_toFun] using
      ((mappingConeToReducedHomotopyEquiv g hg hW hZ).singularHomologyIso M (n + 2)).isIso_hom
  let hPUnit := (isClopen_discrete ({PUnit.unit} : Set PUnit)).hasHomotopyExtensionProperty
  have hIsoEC : IsIso ((singH M (n + 2)).map (TopCat.ofHom (mappingConeToReducedMap cP hcP))) := by
    simpa only [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
      mappingConeToReducedHomotopyEquiv_toFun] using
      ((mappingConeToReducedHomotopyEquiv cP hcP hW hPUnit).singularHomologyIso M (n + 2)).isIso_hom
  have hIsoS : IsIso ((singH M (n + 2)).map
      (TopCat.ofHom (toCMap (reducedMappingConeConstHomeoRedSusp w₀)))) :=
    (singH M (n + 2)).map_isIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (reducedMappingConeConstHomeoRedSusp w₀)).hom
  have _ : IsIso ((singH M (n + 2)).map (TopCat.ofHom (mappingConeToReducedMap g hg)) ≫
      (singH M (n + 2)).map (TopCat.ofHom (ReducedMappingCone.pinch g hg))) := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, hsq, TopCat.ofHom_comp, TopCat.ofHom_comp,
      Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left
    ((singH M (n + 2)).map (TopCat.ofHom (mappingConeToReducedMap g hg))) _

/-- **Nullhomotopic Cofiber Pinch Isomorphism** (`\label{thm:sct-cc-pinch-zero}`):
specialization of `isIso_singularHomology_pinch_of_map_zero` to a nullhomotopic attaching map. -/
theorem isIso_singularHomology_pinch_of_nullhomotopic (M : ModuleCat.{0} ℤ)
    {W Z : Type} [TopologicalSpace W] [T2Space W]
    [TopologicalSpace Z] [T2Space Z] {w₀ : W} {z₀ : Z}
    (g : C(W, Z)) (hg : g w₀ = z₀)
    (hW : HasHomotopyExtensionProperty ({w₀} : Set W))
    (hZ : HasHomotopyExtensionProperty ({z₀} : Set Z))
    (hnull : g.Homotopic (ContinuousMap.const W z₀)) (n : ℕ)
    (hZzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj M).obj
      (TopCat.of Z))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj M).map
      (TopCat.ofHom (ReducedMappingCone.pinch g hg))) := by
  have hg_zero : (singH M (n + 1)).map (TopCat.ofHom g) = 0 := by
    obtain ⟨H⟩ := hnull
    have hH := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom g) (g := TopCat.ofHom (ContinuousMap.const W z₀))
      { toFun := H, continuous_toFun := H.continuous, map_zero_left := H.apply_zero,
        map_one_left := H.apply_one } M (n + 1)
    have hconst : (singH M (n + 1)).map (TopCat.ofHom (ContinuousMap.const W z₀)) = 0 := by
      let e := reducedSingularHomologySuccIso M n
      have hnat := e.hom.naturality (TopCat.ofHom (ContinuousMap.const W z₀))
      have hred0 : (reducedSingularHomologyFunctor M (n + 1)).map
          (TopCat.ofHom (ContinuousMap.const W z₀)) = 0 := by
        have hc : TopCat.ofHom (ContinuousMap.const W z₀) =
            TopCat.ofHom (ContinuousMap.const W PUnit.unit) ≫
              TopCat.ofHom (ContinuousMap.const PUnit z₀) := rfl
        have hz : (reducedSingularHomologyFunctor M (n + 1)).map
            (TopCat.ofHom (ContinuousMap.const W PUnit.unit)) = 0 :=
          (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M
            (TopCat.of PUnit) (n + 1)).eq_of_tgt _ 0
        rw [hc, Functor.map_comp, hz, zero_comp]
      rw [← cancel_epi (e.hom.app (TopCat.of W)), comp_zero, ← hnat, hred0, zero_comp]
    exact hH.trans hconst
  exact isIso_singularHomology_pinch_of_map_zero M g hg hW hZ n hg_zero hZzero

/-- Uniform pinch-to-sphere map `MooreCone k d → MooreSphere (k + 2)` for every `k : ℕ`
(including `k = 0`, `\label{def:sct-ssx-moore-pinch}`). -/
@[expose] def moorePinchSphereMapGen (k d : ℕ) : C(MooreCone k d, MooreSphere (k + 2)) :=
  (⟨sphereSuspHomeo k, (sphereSuspHomeo k).continuous⟩ : C(_, _)).comp
    (ReducedMappingCone.pinch (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))

@[simp]
theorem moorePinchSphereMapGen_basepoint (k d : ℕ) :
    moorePinchSphereMapGen k d (mooreConeBase k d) = sphereNorthPole (k + 2) := by
  change sphereSuspHomeo k (ReducedMappingCone.pinch _ _ _) = _
  rw [ReducedMappingCone.pinch_basepoint, sphereSuspHomeo_basepoint]

/-- **Uniform Moore Pinch Isomorphism** (`\label{thm:sct-cc-moore-pinch}`):
for every `k, d : ℕ` (including `k = 0`, `MC 0 d = P²(d)`) and every `ℤ`-module `M` annihilated
by `d`, `moorePinchSphereMapGen k d` induces an isomorphism on `H_{k+2}(·; M)`. -/
theorem isIso_singularHomology_moorePinchSphereMapGen (M : ModuleCat.{0} ℤ) (k d : ℕ)
    (hdM : (d : ℤ) • 𝟙 M = 0) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj M).map
      (TopCat.ofHom (moorePinchSphereMapGen k d))) := by
  have hg_zero : (singH M (k + 1)).map (TopCat.ofHom (sphereDegreeMap k d)) = 0 := by
    rw [singularHomology_map_sphereDegreeMap M k d]
    have _ := isIso_hurewicz_sphereGenLoop k M
    rw [← cancel_epi (GenLoop.hurewicz M (sphereGenLoop (k + 1))), Preadditive.comp_zsmul,
      Category.comp_id, ← Category.id_comp (GenLoop.hurewicz M (sphereGenLoop (k + 1))),
      ← Preadditive.zsmul_comp, hdM, Limits.zero_comp, Limits.comp_zero]
  have hZzero : IsZero ((singH M (k + 2)).obj (TopCat.of (MooreSphere (k + 1)))) :=
    (isZero_reducedSingularHomologyFunctor_sphere_of_ne M (n := k + 1) (by simp)
      (by omega)).of_iso ((reducedSingularHomologySuccIso M (k + 1)).app _).symm
  have _ : IsIso ((singH M (k + 2)).map (TopCat.ofHom
      (ReducedMappingCone.pinch (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))) :=
    isIso_singularHomology_pinch_of_map_zero M (sphereDegreeMap k d)
      (sphereDegreeMap_northPole k d)
      (hasHomotopyExtensionProperty_singleton_sphere (k + 1) (sphereNorthPole (k + 1)))
      (hasHomotopyExtensionProperty_singleton_sphere (k + 1) (sphereNorthPole (k + 1)))
      k hg_zero hZzero
  have _ : IsIso ((singH M (k + 2)).map (TopCat.ofHom (toCMap (sphereSuspHomeo k)))) :=
    (singH M (k + 2)).map_isIso
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) (sphereSuspHomeo k)).hom
  rw [moorePinchSphereMapGen, TopCat.ofHom_comp, Functor.map_comp]
  exact IsIso.comp_isIso

/-- **Right-Factor Pinch Isomorphism on `MC k d ∧ MC 0 d`** (`\label{thm:sct-cc-pinch-right}`):
for every odd `d`, every `k : ℕ`, and every coefficient module `M`, pinching the right `MC 0 d`
factor of `MC k d ∧ MC 0 d` induces an isomorphism on `H_{k+4}(·; M)`. -/
theorem isIso_singularHomology_pinchRight_mooreConeSmash (M : ModuleCat.{0} ℤ) (k d : ℕ)
    (hd : Odd d) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 4)).obj M).map (TopCat.ofHom
      ((⟨mooreConeSmashSuspS1Homeo k d, (mooreConeSmashSuspS1Homeo k d).continuous⟩ : C(_, _)).comp
        (SmashProduct.map
          (ContinuousMap.id (MooreCone k d)) (ContinuousMap.id_apply (mooreConeBase k d))
          (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
          (ReducedMappingCone.pinch_basepoint _ _))))) := by
  let g := SmashProduct.map (ContinuousMap.id (MooreCone k d))
    (ContinuousMap.id_apply (mooreConeBase k d))
    (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)
  let hg := SmashProduct.map_basepoint (ContinuousMap.id (MooreCone k d))
    (ContinuousMap.id_apply (mooreConeBase k d))
    (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)
  have hhep : HasHomotopyExtensionProperty
      ({SmashProduct.basepoint (mooreConeBase k d) (sphereNorthPole 1)} :
        Set (SmashProduct (MooreCone k d) (mooreConeBase k d)
          (MooreSphere 1) (sphereNorthPole 1))) :=
    hasHomotopyExtensionProperty_smashProduct_basepoint
      (hasHomotopyExtensionProperty_mooreCone_basepoint k d) isClosed_singleton
      (hasHomotopyExtensionProperty_singleton_sphere 1 (sphereNorthPole 1)) isClosed_singleton
  have hZero : IsZero ((singH M (k + 4)).obj
      (TopCat.of (SmashProduct (MooreCone k d) (mooreConeBase k d)
        (MooreSphere 1) (sphereNorthPole 1)))) :=
    (isZero_singularHomology_mooreCone_above M (k + 1) d (k + 4) (by omega)).of_iso
      ((singH M (k + 4)).mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (mooreConeSmashSphereOneHomeo k d)))
  have _ : IsIso ((singH M (k + 4)).map (TopCat.ofHom (ReducedMappingCone.pinch g hg))) :=
    isIso_singularHomology_pinch_of_nullhomotopic M g hg hhep hhep
      (mooreConeSmashDegreeMap_nullhomotopic_of_odd (k := k) hd).homotopic (k + 2) hZero
  let eCone := smashReducedMappingConeHomeo (mooreConeBase k d)
    (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)
  let eOut := (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d)
    (mooreConeSmashSphereOneHomeo_basepoint k d)).trans (reducedSuspensionMooreConeHomeo (k + 1) d)
  have hfac : ((⟨mooreConeSmashSuspS1Homeo k d,
        (mooreConeSmashSuspS1Homeo k d).continuous⟩ : C(_, _)).comp
      (SmashProduct.map
        (ContinuousMap.id (MooreCone k d)) (ContinuousMap.id_apply (mooreConeBase k d))
        (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.pinch_basepoint _ _))) =
      (toCMap eOut).comp ((ReducedMappingCone.pinch g hg).comp (toCMap eCone)) := by
    refine ContinuousMap.ext fun u ↦ ?_
    have hp := DFunLike.congr_fun
      (pinch_comp_smashReducedMappingConeHomeo (mooreConeBase k d)
        (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)) u
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hp ⊢
    rw [mooreConeSmashSuspS1Homeo_apply]
    exact congrArg eOut hp.symm
  have _ : IsIso ((singH M (k + 4)).map (TopCat.ofHom (toCMap eCone))) :=
    (singH M (k + 4)).map_isIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eCone).hom
  have _ : IsIso ((singH M (k + 4)).map (TopCat.ofHom (toCMap eOut))) :=
    (singH M (k + 4)).map_isIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eOut).hom
  rw [hfac, TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso

end CofiberPinchIsomorphisms

/-! ### 4. General Coefficient Cross-Product Reduction & Uniform Moore Fundamental Classes -/

section CoefficientReductionAndMooreFund

/-- Image of the integral sphere fundamental class `[S^{n+1}] ∈ H_{n+1}(S^{n+1}; ℤ)` under a
coefficient morphism `q : ℤ ⟶ M` (`\label{def:sct-ssc-moore-fund-gen}`). -/
@[expose] def sphereFundClassGenCoeff (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj M).obj
      (TopCat.of (MooreSphere (n + 1))) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).map q).app
      (TopCat.of (MooreSphere (n + 1)))).hom
    ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1))).hom 1)

/-- **General Coefficient Cross-Product Fundamental-Class Law**
(`\label{thm:sct-ssc-sphere-cross}`): for any `ℤ`-module `M`, coefficient reduction
`q : ℤ ⟶ M`, and pairing `μ : M ⊗ M ⟶ M` with `(λ_ ℤ).hom ≫ q = (q ⊗ₘ q) ≫ μ`,
`sphereSmashMap p q'` maps `[S^{p+1}]_M ×_μ [S^{q'+1}]_M` to
`sphereSmashSign p q' • [S^{p+q'+2}]_M`. -/
theorem sphereSmashMap_coeffCross_eq_sign_smul (M : ModuleCat.{0} ℤ)
    (q : ModuleCat.of ℤ ℤ ⟶ M) (μ : M ⊗ M ⟶ M)
    (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ) (p q' : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q' + 1))).obj M).map
        (TopCat.ofHom (sphereSmashMap p q'))).hom
      ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
          (TopCat.of (MooreSphere (p + 1))) (TopCat.of (MooreSphere (q' + 1)))
          M M (p + 1) (q' + 1) (p + 1 + (q' + 1)) rfl ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1 + (q' + 1))).map μ).app
          (TopCat.of (MooreSphere (p + 1)) ⊗ TopCat.of (MooreSphere (q' + 1)))).hom
        (sphereFundClassGenCoeff M q p ⊗ₜ[ℤ] sphereFundClassGenCoeff M q q')) =
      sphereSmashSign p q' • sphereFundClassGenCoeff M q (p + 1 + q') := by
  let P := p + 1
  let Q := q' + 1
  let N := P + Q
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let SX := TopCat.of (MooreSphere P)
  let SY := TopCat.of (MooreSphere Q)
  let SN := TopCat.of (MooreSphere N)
  let a := (GenLoop.hurewicz M_Z (sphereGenLoop P)).hom 1
  let b := (GenLoop.hurewicz M_Z (sphereGenLoop Q)).hom 1
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) N
  let crossZ : (singH M_Z N).obj (SX ⊗ SY) :=
    (TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) SX SY M_Z M_Z P Q N rfl ≫
      (F.map (λ_ M_Z).hom).app (SX ⊗ SY)).hom (a ⊗ₜ[ℤ] b)
  have hcross_red :
      (TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) SX SY M M P Q N rfl ≫
          (F.map μ).app (SX ⊗ SY)).hom
        (sphereFundClassGenCoeff M q p ⊗ₜ[ℤ] sphereFundClassGenCoeff M q q') =
      ((F.map q).app (SX ⊗ SY)).hom crossZ := by
    have hnat := TopCat.singularHomologyCross_coefficient_naturality (C := ModuleCat.{0} ℤ)
      SX SY q q P Q N rfl
    have h1 := congrArg (fun ψ ↦ (ψ ≫ (F.map μ).app (SX ⊗ SY)).hom (a ⊗ₜ[ℤ] b)) hnat
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
      at h1
    change ((F.map μ).app (SX ⊗ SY)).hom
      ((TopCat.singularHomologyCross SX SY M M P Q N rfl).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) P).map q).app SX).hom a ⊗ₜ[ℤ]
         (((singularHomologyFunctor (ModuleCat.{0} ℤ) Q).map q).app SY).hom b)) = _
    refine h1.trans ?_
    have h2 : (F.map (q ⊗ₘ q)).app (SX ⊗ SY) ≫ (F.map μ).app (SX ⊗ SY) =
        (F.map (λ_ M_Z).hom).app (SX ⊗ SY) ≫ (F.map q).app (SX ⊗ SY) := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, ← hqμ, Functor.map_comp, NatTrans.comp_app]
    exact congrArg (fun ψ ↦ ψ.hom ((TopCat.singularHomologyCross SX SY M_Z M_Z P Q N rfl).hom
      (a ⊗ₜ[ℤ] b))) h2
  rw [hcross_red]
  have hstep := congrArg (fun ψ ↦ ψ.hom crossZ)
    ((F.map q).naturality (TopCat.ofHom (sphereSmashMap p q'))).symm
  simp only [ModuleCat.hom_comp] at hstep
  refine hstep.trans ?_
  change ((F.map q).app SN).hom (((singH M_Z N).map (TopCat.ofHom (sphereSmashMap p q'))).hom
    crossZ) = _
  rw [sphereSmashMap_cross_eq_sphereSmashSign p q', map_zsmul]
  rfl

/-- Uniform Moore fundamental class in `H_{k+2}(MooreCone k d; M)` for every `k : ℕ` (including
`k = 0`) and every `ℤ`-module `M` annihilated by `d` (`\label{def:sct-ssc-moore-fund-gen}`). -/
@[expose] def mooreFundClassGenCoeff (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (k d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj M).obj (TopCat.of (MooreCone k d)) :=
  have _ := isIso_singularHomology_moorePinchSphereMapGen M k d hdM
  (inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj M).map
      (TopCat.ofHom (moorePinchSphereMapGen k d)))).hom
    (sphereFundClassGenCoeff M q (k + 1))

@[simp]
theorem moorePinchSphereMapGen_mooreFundClassGenCoeff (M : ModuleCat.{0} ℤ)
    (q : ModuleCat.of ℤ ℤ ⟶ M) (k d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj M).map
        (TopCat.ofHom (moorePinchSphereMapGen k d))).hom
      (mooreFundClassGenCoeff M q k d hdM) =
      sphereFundClassGenCoeff M q (k + 1) := by
  have _ := isIso_singularHomology_moorePinchSphereMapGen M k d hdM
  change (inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj M).map
      (TopCat.ofHom (moorePinchSphereMapGen k d))) ≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj M).map
      (TopCat.ofHom (moorePinchSphereMapGen k d))).hom _ = _
  rw [IsIso.inv_hom_id]
  rfl

end CoefficientReductionAndMooreFund

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereSmashCross
