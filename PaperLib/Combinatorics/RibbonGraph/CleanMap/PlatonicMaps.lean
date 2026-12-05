module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SurfaceBridge

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Spherical Platonic Triangulations (Tetrahedron, Octahedron, Icosahedron)

Constructs the three remaining regular triangulations of the `2`-sphere as face-first
`PaperLib.RibbonGraph` instances (`RibbonGraphTriangulation.tetraMap`,
`RibbonGraphTriangulation.octMap`, `RibbonGraphTriangulation.icoMap`) for vertex degrees `k = 3`,
`4`, and `5`, establishes their connectivity, triangularity, vertex counts, regular vertex degrees,
and genus `0`, and provides explicit vertex-disjoint face bases on the tetrahedron and icosahedron
needed for higher-degree handle-addition families.

## Main declarations

* `RibbonGraphTriangulation.tetraMap`, `RibbonGraphTriangulation.isConnected_tetraMap`,
  `RibbonGraphTriangulation.isTriangulation_tetraMap`,
  `RibbonGraphTriangulation.vertexCount_tetraMap`, `RibbonGraphTriangulation.vertexDegree_tetraMap`,
  `RibbonGraphTriangulation.genus_tetraMap`,
  `RibbonGraphTriangulation.tetraMap_regular_triangulation`,
  `RibbonGraphTriangulation.tetraMap_four_face_basis`: the `4`-vertex, `4`-face `3`-regular
  tetrahedron triangulation of genus `0` and its oriented `4`-face basis.
* `RibbonGraphTriangulation.octMap`, `RibbonGraphTriangulation.isConnected_octMap`,
  `RibbonGraphTriangulation.isTriangulation_octMap`,
  `RibbonGraphTriangulation.vertexCount_octMap`, `RibbonGraphTriangulation.vertexDegree_octMap`,
  `RibbonGraphTriangulation.genus_octMap`, `RibbonGraphTriangulation.octMap_regular_triangulation`:
  the `6`-vertex, `8`-face `4`-regular octahedron triangulation of genus `0`.
* `RibbonGraphTriangulation.icoMap`, `RibbonGraphTriangulation.isConnected_icoMap`,
  `RibbonGraphTriangulation.isTriangulation_icoMap`,
  `RibbonGraphTriangulation.vertexCount_icoMap`, `RibbonGraphTriangulation.vertexDegree_icoMap`,
  `RibbonGraphTriangulation.genus_icoMap`, `RibbonGraphTriangulation.icoMap_regular_triangulation`,
  `RibbonGraphTriangulation.icoMap_four_face_basis`: the `12`-vertex, `20`-face `5`-regular
  icosahedron triangulation of genus `0` and its four vertex-disjoint triangular faces covering all
  `12` vertices.
-/

public section

open PaperLib
universe u

namespace RibbonGraphTriangulation

open TauCeti PaperLib.RibbonGraph

section PolyBase

private theorem sameCycle_iff_exists_nat_pow {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x y : α) : σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  have _ := Fintype.ofFinite α
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨(n % (orderOf σ : ℤ)).toNat, ?_⟩
  rw [← hn, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by positivity))]
  conv_rhs => rw [← Int.emod_add_mul_ediv n (orderOf σ : ℤ), zpow_add, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

private theorem perm_sameCycle_invariant {α β : Type*} [Finite α] (σ : Equiv.Perm α)
    (f : α → β) (hstep : ∀ x, f (σ x) = f x) {x y : α} (hsc : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow σ x y).mp hsc
  clear hsc
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]

private noncomputable def vertexEquivOf (N : PaperLib.RibbonGraph.{u}) {β : Type*} (f : N.D → β)
    (hstep : ∀ d, f (N.rot d) = f d) (hinj : ∀ d₁ d₂, f d₁ = f d₂ → N.rot.SameCycle d₁ d₂)
    (hsurj : Function.Surjective f) : N.Vertex ≃ β :=
  Equiv.ofBijective (Quotient.lift f fun _ _ ↦ perm_sameCycle_invariant N.rot f hstep)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨d₁, rfl⟩ := N.vertexOf_surjective q₁
      obtain ⟨d₂, rfl⟩ := N.vertexOf_surjective q₂
      exact N.vertexOf_eq_vertexOf_iff.mpr (hinj d₁ d₂ hEq),
     fun b ↦ by obtain ⟨d, rfl⟩ := hsurj b; exact ⟨N.vertexOf d, rfl⟩⟩

private theorem minimalPeriod_eq_three_of_cycle {N : PaperLib.RibbonGraph.{u}} {x y z : N.D}
    (hxy : x ≠ y) (hxz : x ≠ z) (h1 : N.facePerm x = y) (h2 : N.facePerm y = z)
    (h3 : N.facePerm z = x) : N.faceDegree (N.faceOf x) = 3 := by
  rw [N.faceDegree_faceOf_eq_minimalPeriod]
  have hle := (show Function.IsPeriodicPt N.facePerm 3 x by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, h1, h2, h3]).minimalPeriod_le (by omega)
  have hpos := (N.faceDegree_faceOf_eq_minimalPeriod x) ▸ N.faceDegree_pos (N.faceOf x)
  have hit := Function.iterate_minimalPeriod (f := N.facePerm) (x := x)
  by_contra hne
  have hm : Function.minimalPeriod N.facePerm x = 1 ∨
      Function.minimalPeriod N.facePerm x = 2 := by omega
  rcases hm with h | h <;> rw [h] at hit
  · exact hxy (h1.symm.trans hit).symm
  · exact hxz (by simp [h1, h2] at hit; exact hit.symm)

private def polyFacePerm (F : ℕ) : Equiv.Perm (Fin (3 * F)) where
  toFun d := ⟨3 * (d.1 / 3) + (d.1 + 1) % 3, by omega⟩
  invFun d := ⟨3 * (d.1 / 3) + (d.1 + 2) % 3, by omega⟩
  left_inv d := Fin.ext (by dsimp only; omega)
  right_inv d := Fin.ext (by dsimp only; omega)

private theorem polyFacePerm_apply (F : ℕ) (d : Fin (3 * F)) :
    (polyFacePerm F d).1 = 3 * (d.1 / 3) + (d.1 + 1) % 3 := rfl

private theorem polyFacePerm_cube (F : ℕ) (d : Fin (3 * F)) :
    polyFacePerm F (polyFacePerm F (polyFacePerm F d)) = d := by
  apply Fin.ext
  rw [polyFacePerm_apply, polyFacePerm_apply, polyFacePerm_apply]
  omega

private theorem faceOf_ne_of_div_three_ne {F : ℕ} (edgeRev : Equiv.Perm (Fin (3 * F)))
    (hpm : IsPerfectMatching edgeRev) {x y : Fin (3 * F)} (hne : x.1 / 3 ≠ y.1 / 3) :
    let M := ofFaceEdgeRev (Fin (3 * F)) (polyFacePerm F) edgeRev hpm
    M.faceOf x ≠ M.faceOf y := by
  intro M hEq
  have hfp : M.facePerm = polyFacePerm F := facePerm_ofFaceEdgeRev _ _ _ _
  have hsc : (polyFacePerm F).SameCycle x y := hfp ▸ M.faceOf_eq_faceOf_iff.mp hEq
  have hinv : ∀ d : Fin (3 * F), (polyFacePerm F d).1 / 3 = d.1 / 3 := fun d ↦ by
    rw [polyFacePerm_apply]; omega
  exact hne (perm_sameCycle_invariant (polyFacePerm F) (fun d ↦ d.1 / 3) hinv hsc)

private abbrev polyBaseRaw (F : ℕ) (edgeRev : Equiv.Perm (Fin (3 * F)))
    (hpm : IsPerfectMatching edgeRev) : PaperLib.RibbonGraph.{0} where
  D := Fin (3 * F)
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := edgeRev * (polyFacePerm F)⁻¹
  edgeRev := edgeRev
  isPerfectMatching_edgeRev := hpm

private theorem isTriangulation_polyFacePerm {F : ℕ} (edgeRev : Equiv.Perm (Fin (3 * F)))
    (hpm : IsPerfectMatching edgeRev) :
    (ofFaceEdgeRev (Fin (3 * F)) (polyFacePerm F) edgeRev hpm).IsTriangulation := by
  change (polyBaseRaw F edgeRev hpm).IsTriangulation
  let M := polyBaseRaw F edgeRev hpm
  rw [M.isTriangulation_iff]
  intro f
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  have hfp : M.facePerm = polyFacePerm F := by
    change (ofFaceEdgeRev (Fin (3 * F)) (polyFacePerm F) edgeRev hpm).facePerm = _
    exact facePerm_ofFaceEdgeRev _ _ _ _
  have h1 : M.facePerm d ≠ d := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hfp, polyFacePerm_apply] at hv
    omega
  have h2 : M.facePerm (M.facePerm d) ≠ d := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hfp, polyFacePerm_apply, polyFacePerm_apply] at hv
    omega
  have h3 : M.facePerm (M.facePerm (M.facePerm d)) = d := by
    rw [hfp]
    exact polyFacePerm_cube F d
  exact minimalPeriod_eq_three_of_cycle h1.symm h2.symm rfl rfl h3

private theorem polyBase_props (F V k : ℕ) [NeZero V]
    (edgeRev : Equiv.Perm (Fin (3 * F))) (hpm : IsPerfectMatching edgeRev)
    (vOf : Fin (3 * F) → Fin V) (rep : Fin V → Fin (3 * F))
    (kStep : Fin (3 * F) → ℕ) (steps : Fin V → List Bool)
    (hrot_inv : ∀ d : Fin (3 * F),
      vOf (edgeRev ⟨3 * (d.1 / 3) + (d.1 + 2) % 3, by omega⟩) = vOf d)
    (hrep : ∀ v : Fin V, vOf (rep v) = v)
    (hstep : ∀ d : Fin (3 * F),
      ((fun x ↦ edgeRev ⟨3 * (x.1 / 3) + (x.1 + 2) % 3, by omega⟩)^[kStep d])
        (rep (vOf d)) = d)
    (hdeg : ∀ v : Fin V, (Finset.univ.filter fun d : Fin (3 * F) ↦ vOf d = v).card = k)
    (hconn : ∀ v : Fin V, (steps v).foldl
      (fun d b ↦ if b then edgeRev ⟨3 * (d.1 / 3) + (d.1 + 2) % 3, by omega⟩ else edgeRev d)
      (rep 0) = rep v) :
    let M := ofFaceEdgeRev (Fin (3 * F)) (polyFacePerm F) edgeRev hpm
    M.IsConnected ∧ M.IsTriangulation ∧ M.vertexCount = V ∧
      (∀ v : M.Vertex, M.vertexDegree v = k) ∧
      (∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ ↔ vOf d₁ = vOf d₂) := by
  change (let M := polyBaseRaw F edgeRev hpm; M.IsConnected ∧ M.IsTriangulation ∧
    M.vertexCount = V ∧ (∀ v : M.Vertex, M.vertexDegree v = k) ∧
    (∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ ↔ vOf d₁ = vOf d₂))
  dsimp only
  let M := polyBaseRaw F edgeRev hpm
  have hrot_eq (d : Fin (3 * F)) :
      M.rot d = edgeRev ⟨3 * (d.1 / 3) + (d.1 + 2) % 3, by omega⟩ := rfl
  have hrot_v (d : Fin (3 * F)) : vOf (M.rot d) = vOf d := by rw [hrot_eq]; exact hrot_inv d
  have hpow_step (d : Fin (3 * F)) : (M.rot ^ kStep d) (rep (vOf d)) = d := by
    have hiter : ∀ n x, (M.rot ^ n) x =
        ((fun y ↦ edgeRev ⟨3 * (y.1 / 3) + (y.1 + 2) % 3, by omega⟩)^[n]) x := by
      intro n x
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih, hrot_eq]
    rw [hiter]; exact hstep d
  have hsc (d₁ d₂ : Fin (3 * F)) (hv : vOf d₁ = vOf d₂) : M.rot.SameCycle d₁ d₂ := by
    have h1 : M.rot.SameCycle (rep (vOf d₁)) d₁ := ⟨kStep d₁, by rw [zpow_natCast, hpow_step]⟩
    have h2 : M.rot.SameCycle (rep (vOf d₂)) d₂ := ⟨kStep d₂, by rw [zpow_natCast, hpow_step]⟩
    rw [hv] at h1
    exact h1.symm.trans h2
  have hv_iff (d₁ d₂ : Fin (3 * F)) : M.vertexOf d₁ = M.vertexOf d₂ ↔ vOf d₁ = vOf d₂ :=
    ⟨fun h ↦ perm_sameCycle_invariant M.rot vOf hrot_v (M.vertexOf_eq_vertexOf_iff.mp h),
     fun h ↦ M.vertexOf_eq_vertexOf_iff.mpr (hsc d₁ d₂ h)⟩
  have heV : M.Vertex ≃ Fin V :=
    vertexEquivOf M vOf hrot_v hsc fun v ↦ ⟨rep v, hrep v⟩
  have hfold : ∀ (l : List Bool) (d₀ : Fin (3 * F)),
      ∃ g : M.monodromyGroup, g • d₀ = l.foldl
        (fun d b ↦ if b then edgeRev ⟨3 * (d.1 / 3) + (d.1 + 2) % 3, by omega⟩ else edgeRev d)
        d₀ := by
    intro l
    induction l with
    | nil => intro d₀; exact ⟨1, one_smul _ _⟩
    | cons b bs ih =>
      intro d₀
      obtain ⟨g, hg⟩ := ih
        (if b then edgeRev ⟨3 * (d₀.1 / 3) + (d₀.1 + 2) % 3, by omega⟩ else edgeRev d₀)
      let s : M.monodromyGroup :=
        if b then ⟨M.rot, M.rot_mem_monodromyGroup⟩
        else ⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩
      refine ⟨g * s, ?_⟩
      rw [mul_smul]
      have hs : s • d₀ =
          if b then edgeRev ⟨3 * (d₀.1 / 3) + (d₀.1 + 2) % 3, by omega⟩ else edgeRev d₀ := by
        cases b
        · rfl
        · exact hrot_eq d₀
      rw [hs, hg]; rfl
  have hreach (d : Fin (3 * F)) : ∃ g : M.monodromyGroup, g • rep 0 = d := by
    obtain ⟨g₁, hg₁⟩ := hfold (steps (vOf d)) (rep 0)
    rw [hconn (vOf d)] at hg₁
    let g₂ : M.monodromyGroup := ⟨M.rot ^ kStep d, pow_mem M.rot_mem_monodromyGroup _⟩
    refine ⟨g₂ * g₁, ?_⟩
    rw [mul_smul, hg₁]
    exact hpow_step d
  have hmc : M.IsConnected := by
    rw [M.isConnected_iff]
    refine ⟨⟨rep 0⟩, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨gx, hgx⟩ := hreach x
    obtain ⟨gy, hgy⟩ := hreach y
    exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩
  have hV : M.vertexCount = V := by
    rw [M.vertexCount_def, Fintype.card_congr heV, Fintype.card_fin]
  have hdegM : ∀ v : M.Vertex, M.vertexDegree v = k := by
    intro v
    obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
    rw [M.vertexDegree_def,
      show (Finset.univ.filter fun x : Fin (3 * F) ↦ M.vertexOf x = M.vertexOf d) =
        Finset.univ.filter fun x : Fin (3 * F) ↦ vOf x = vOf d from by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hv_iff x d]
    exact hdeg (vOf d)
  have htri : M.IsTriangulation := isTriangulation_polyFacePerm edgeRev hpm
  exact ⟨hmc, htri, hV, hdegM, hv_iff⟩

private theorem genus_zero_of_regular_triangulation {M : PaperLib.RibbonGraph.{0}} {k V : ℕ}
    (hc : M.IsConnected) (ht : M.IsTriangulation) (hV : M.vertexCount = V)
    (hreg : ∀ v : M.Vertex, M.vertexDegree v = k)
    (hrel : (V : ℤ) * (6 - (k : ℤ)) = 12) : M.genus = 0 := by
  have hsum := M.euler_degree_sum_of_isTriangulation ht
  have hv : ∑ v : M.Vertex, (6 - (M.vertexDegree v : ℤ)) = (V : ℤ) * (6 - (k : ℤ)) := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hreg v], Finset.sum_const, Finset.card_univ,
      ← M.vertexCount_def, hV, nsmul_eq_mul]
  have hχ := hc.two_sub_two_mul_genus
  omega

end PolyBase

section PlatonicConstructions

private def tetraRevFun : Fin 12 → Fin 12 :=
  ![6, 10, 5, 9, 7, 2, 0, 4, 11, 3, 1, 8]

private def tetraEdgeRev : Equiv.Perm (Fin 12) :=
  ⟨tetraRevFun, tetraRevFun, by decide, by decide⟩

private theorem isPerfectMatching_tetraEdgeRev : IsPerfectMatching tetraEdgeRev := by
  rw [isPerfectMatching_iff]; decide

/-- The `4`-vertex, `4`-face `3`-regular spherical tetrahedron map on `Fin 12`, constructed
face-first via `ofFaceEdgeRev`. -/
def tetraMap : PaperLib.RibbonGraph.{0} :=
  ofFaceEdgeRev (Fin 12) (polyFacePerm 4) tetraEdgeRev isPerfectMatching_tetraEdgeRev

private def tetraVOf : Fin 12 → Fin 4 := ![0, 1, 2, 2, 3, 0, 1, 0, 3, 3, 2, 1]

private def tetraRep : Fin 4 → Fin 12 := ![0, 1, 2, 4]

private def tetraKStep : Fin 12 → ℕ := ![0, 0, 0, 2, 0, 1, 1, 2, 2, 1, 1, 2]

private def tetraSteps : Fin 4 → List Bool :=
  ![[], [false, true, true], [true, false], [true, true, false]]

private theorem tetraMap_props :
    tetraMap.IsConnected ∧ tetraMap.IsTriangulation ∧ tetraMap.vertexCount = 4 ∧
      (∀ v : tetraMap.Vertex, tetraMap.vertexDegree v = 3) ∧
      (∀ d₁ d₂ : tetraMap.D, tetraMap.vertexOf d₁ = tetraMap.vertexOf d₂ ↔
        tetraVOf d₁ = tetraVOf d₂) :=
  polyBase_props 4 4 3 tetraEdgeRev isPerfectMatching_tetraEdgeRev tetraVOf tetraRep tetraKStep
    tetraSteps (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `tetraMap` is connected. -/
@[simp] theorem isConnected_tetraMap : tetraMap.IsConnected := tetraMap_props.1

/-- `tetraMap` is a triangulation. -/
@[simp] theorem isTriangulation_tetraMap : tetraMap.IsTriangulation := tetraMap_props.2.1

/-- `tetraMap` has `4` vertices. -/
@[simp] theorem vertexCount_tetraMap : tetraMap.vertexCount = 4 := tetraMap_props.2.2.1

/-- Every vertex of `tetraMap` has degree `3`. -/
@[simp] theorem vertexDegree_tetraMap (v : tetraMap.Vertex) : tetraMap.vertexDegree v = 3 :=
  tetraMap_props.2.2.2.1 v

/-- `tetraMap` has genus `0`. -/
@[simp] theorem genus_tetraMap : tetraMap.genus = 0 :=
  genus_zero_of_regular_triangulation isConnected_tetraMap isTriangulation_tetraMap
    vertexCount_tetraMap vertexDegree_tetraMap (by norm_num)

/-- `tetraMap` is a connected `3`-regular triangulation on `4` vertices of genus `0`. -/
theorem tetraMap_regular_triangulation :
    tetraMap.IsConnected ∧ tetraMap.IsTriangulation ∧ tetraMap.vertexCount = 4 ∧
      (∀ v : tetraMap.Vertex, tetraMap.vertexDegree v = 3) ∧ tetraMap.genus = 0 :=
  ⟨isConnected_tetraMap, isTriangulation_tetraMap, vertexCount_tetraMap, vertexDegree_tetraMap,
    genus_tetraMap⟩

/-- `tetraMap` admits four distinct triangular faces covering all four vertices with oriented
boundary triples `(v₀, v₁, v₂)`, `(v₂, v₃, v₀)`, `(v₁, v₀, v₃)`, `(v₃, v₂, v₁)`. -/
theorem tetraMap_four_face_basis :
    ∃ (vs : Fin 4 → tetraMap.Vertex) (fs : Fin 4 → tetraMap.D),
      Function.Injective vs ∧ (∀ v : tetraMap.Vertex, ∃ i : Fin 4, v = vs i) ∧
      (Pairwise fun i j ↦ tetraMap.faceOf (fs i) ≠ tetraMap.faceOf (fs j)) ∧
      (∀ i : Fin 4, tetraMap.faceDegree (tetraMap.faceOf (fs i)) = 3) ∧
      (tetraMap.vertexOf ((tetraMap.facePerm ^ 0) (fs 0)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 1) (fs 0)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 2) (fs 0))) = (vs 0, vs 1, vs 2) ∧
      (tetraMap.vertexOf ((tetraMap.facePerm ^ 0) (fs 1)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 1) (fs 1)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 2) (fs 1))) = (vs 2, vs 3, vs 0) ∧
      (tetraMap.vertexOf ((tetraMap.facePerm ^ 0) (fs 2)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 1) (fs 2)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 2) (fs 2))) = (vs 1, vs 0, vs 3) ∧
      (tetraMap.vertexOf ((tetraMap.facePerm ^ 0) (fs 3)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 1) (fs 3)),
        tetraMap.vertexOf ((tetraMap.facePerm ^ 2) (fs 3))) = (vs 3, vs 2, vs 1) := by
  obtain ⟨_, ht, _, _, hviff⟩ := tetraMap_props
  let vs : Fin 4 → tetraMap.Vertex := fun i ↦ tetraMap.vertexOf (tetraRep i)
  let fs : Fin 4 → Fin 12 := ![0, 3, 6, 9]
  have hvinj : Function.Injective vs := fun i j hij ↦ by
    have h := (hviff (tetraRep i) (tetraRep j)).mp hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hvcov (v : tetraMap.Vertex) : ∃ i : Fin 4, v = vs i := by
    obtain ⟨d, rfl⟩ := tetraMap.vertexOf_surjective v
    have hd : ∀ x : Fin 12, tetraVOf x = tetraVOf (tetraRep (tetraVOf x)) := by decide
    exact ⟨tetraVOf d, (hviff d (tetraRep (tetraVOf d))).mpr (hd d)⟩
  have hfdisj : Pairwise fun i j ↦ tetraMap.faceOf (fs i) ≠ tetraMap.faceOf (fs j) := by
    intro i j hij
    change (ofFaceEdgeRev (Fin (3 * 4)) (polyFacePerm 4) tetraEdgeRev
      isPerfectMatching_tetraEdgeRev).faceOf (fs i) ≠ _
    exact faceOf_ne_of_div_three_ne (F := 4) tetraEdgeRev isPerfectMatching_tetraEdgeRev
      (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
  have hfp : tetraMap.facePerm = polyFacePerm 4 := facePerm_ofFaceEdgeRev _ _ _ _
  have hv (d : Fin 12) (i : Fin 4) (hd : tetraVOf d = i) : tetraMap.vertexOf d = vs i :=
    (hviff d (tetraRep i)).mpr (hd.trans (by fin_cases i <;> decide))
  refine ⟨vs, fs, hvinj, hvcov, hfdisj, fun i ↦ (tetraMap.isTriangulation_iff.mp ht) _,
    ?_, ?_, ?_, ?_⟩
  · rw [hfp]
    exact Prod.ext (hv _ 0 (by decide)) (Prod.ext (hv _ 1 (by decide)) (hv _ 2 (by decide)))
  · rw [hfp]
    exact Prod.ext (hv _ 2 (by decide)) (Prod.ext (hv _ 3 (by decide)) (hv _ 0 (by decide)))
  · rw [hfp]
    exact Prod.ext (hv _ 1 (by decide)) (Prod.ext (hv _ 0 (by decide)) (hv _ 3 (by decide)))
  · rw [hfp]
    exact Prod.ext (hv _ 3 (by decide)) (Prod.ext (hv _ 2 (by decide)) (hv _ 1 (by decide)))

private def octRevFun : Fin 24 → Fin 24 :=
  ![11, 13, 3, 2, 16, 6, 5, 19, 9, 8, 22, 0, 17, 1, 21, 20, 4, 12, 23, 7, 15, 14, 10, 18]

private def octEdgeRev : Equiv.Perm (Fin 24) :=
  ⟨octRevFun, octRevFun, by decide, by decide⟩

private theorem isPerfectMatching_octEdgeRev : IsPerfectMatching octEdgeRev := by
  rw [isPerfectMatching_iff]; decide

/-- The `6`-vertex, `8`-face `4`-regular spherical octahedron map on `Fin 24`, constructed
face-first via `ofFaceEdgeRev`. -/
def octMap : PaperLib.RibbonGraph.{0} :=
  ofFaceEdgeRev (Fin 24) (polyFacePerm 8) octEdgeRev isPerfectMatching_octEdgeRev

private def octVOf : Fin 24 → Fin 6 :=
  ![0, 1, 2, 0, 2, 3, 0, 3, 4, 0, 4, 1, 5, 2, 1, 5, 3, 2, 5, 4, 3, 5, 1, 4]

private def octRep : Fin 6 → Fin 24 := ![0, 1, 2, 5, 8, 12]

private def octKStep : Fin 24 → ℕ :=
  ![0, 0, 0, 1, 3, 0, 2, 3, 0, 3, 3, 1, 0, 1, 3, 3, 1, 2, 2, 1, 2, 1, 2, 2]

private def octSteps : Fin 6 → List Bool :=
  ![[], [true, false, true, false], [true, false], [true, true, false],
    [true, true, true, false], [true, false, true, true, false]]

private theorem octMap_props :
    octMap.IsConnected ∧ octMap.IsTriangulation ∧ octMap.vertexCount = 6 ∧
      (∀ v : octMap.Vertex, octMap.vertexDegree v = 4) ∧
      (∀ d₁ d₂ : octMap.D, octMap.vertexOf d₁ = octMap.vertexOf d₂ ↔ octVOf d₁ = octVOf d₂) :=
  polyBase_props 8 6 4 octEdgeRev isPerfectMatching_octEdgeRev octVOf octRep octKStep octSteps
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `octMap` is connected. -/
@[simp] theorem isConnected_octMap : octMap.IsConnected := octMap_props.1

/-- `octMap` is a triangulation. -/
@[simp] theorem isTriangulation_octMap : octMap.IsTriangulation := octMap_props.2.1

/-- `octMap` has `6` vertices. -/
@[simp] theorem vertexCount_octMap : octMap.vertexCount = 6 := octMap_props.2.2.1

/-- Every vertex of `octMap` has degree `4`. -/
@[simp] theorem vertexDegree_octMap (v : octMap.Vertex) : octMap.vertexDegree v = 4 :=
  octMap_props.2.2.2.1 v

/-- `octMap` has genus `0`. -/
@[simp] theorem genus_octMap : octMap.genus = 0 :=
  genus_zero_of_regular_triangulation isConnected_octMap isTriangulation_octMap
    vertexCount_octMap vertexDegree_octMap (by norm_num)

/-- `octMap` is a connected `4`-regular triangulation on `6` vertices of genus `0`. -/
theorem octMap_regular_triangulation :
    octMap.IsConnected ∧ octMap.IsTriangulation ∧ octMap.vertexCount = 6 ∧
      (∀ v : octMap.Vertex, octMap.vertexDegree v = 4) ∧ octMap.genus = 0 :=
  ⟨isConnected_octMap, isTriangulation_octMap, vertexCount_octMap, vertexDegree_octMap,
    genus_octMap⟩

private def lookup60 {α : Type} (b0 b1 b2 b3 b4 : Fin 12 → α) (d : Fin 60) : α :=
  if h0 : d.1 < 12 then b0 ⟨d.1, h0⟩
  else if h1 : d.1 < 24 then b1 ⟨d.1 - 12, by omega⟩
  else if h2 : d.1 < 36 then b2 ⟨d.1 - 24, by omega⟩
  else if h3 : d.1 < 48 then b3 ⟨d.1 - 36, by omega⟩
  else b4 ⟨d.1 - 48, by have := d.2; omega⟩

private def icoRevFun : Fin 60 → Fin 60 :=
  lookup60
    ![14, 15, 3, 2, 18, 6, 5, 21, 9, 8, 24, 12]
    ![11, 27, 0, 1, 43, 32, 4, 31, 35, 7, 34, 38]
    ![10, 37, 41, 13, 40, 44, 46, 19, 17, 49, 22, 20]
    ![52, 25, 23, 55, 28, 26, 58, 16, 29, 50, 30, 57]
    ![53, 33, 45, 56, 36, 48, 59, 39, 51, 47, 42, 54]

private def icoEdgeRev : Equiv.Perm (Fin 60) :=
  ⟨icoRevFun, icoRevFun, by decide, by decide⟩

private theorem isPerfectMatching_icoEdgeRev : IsPerfectMatching icoEdgeRev := by
  rw [isPerfectMatching_iff]; decide

/-- The `12`-vertex, `20`-face `5`-regular spherical icosahedron map on `Fin 60`, constructed
face-first via `ofFaceEdgeRev`. -/
def icoMap : PaperLib.RibbonGraph.{0} :=
  ofFaceEdgeRev (Fin 60) (polyFacePerm 20) icoEdgeRev isPerfectMatching_icoEdgeRev

private def icoVOf : Fin 60 → Fin 12 :=
  lookup60
    ![0, 1, 2, 0, 2, 3, 0, 3, 4, 0, 4, 5]
    ![0, 5, 1, 2, 1, 6, 3, 2, 7, 4, 3, 8]
    ![5, 4, 9, 1, 5, 10, 6, 7, 2, 7, 8, 3]
    ![8, 9, 4, 9, 10, 5, 10, 6, 1, 11, 7, 6]
    ![11, 8, 7, 11, 9, 8, 11, 10, 9, 11, 6, 10]

private def icoRep : Fin 12 → Fin 60 := ![0, 1, 2, 5, 8, 11, 17, 20, 23, 26, 29, 45]

private def icoKStep : Fin 60 → ℕ :=
  lookup60
    ![0, 0, 0, 1, 4, 0, 2, 4, 0, 3, 4, 0]
    ![4, 4, 1, 1, 4, 0, 1, 3, 0, 1, 3, 0]
    ![1, 3, 0, 2, 3, 0, 4, 1, 2, 4, 1, 2]
    ![4, 1, 2, 4, 1, 2, 4, 1, 3, 0, 2, 3]
    ![4, 2, 3, 3, 2, 3, 2, 2, 3, 1, 2, 3]

private def icoSteps : Fin 12 → List Bool :=
  ![[], [true, false, true, false], [true, false], [true, true, false],
    [true, true, true, false], [false, true, false, true],
    [true, false, true, true, false], [true, true, false, true, true, false],
    [true, true, true, false, true, true, false],
    [false, true, false, true, true, true, false],
    [false, true, true, false],
    [true, false, true, true, true, false, true, true, false]]

private theorem icoMap_props :
    icoMap.IsConnected ∧ icoMap.IsTriangulation ∧ icoMap.vertexCount = 12 ∧
      (∀ v : icoMap.Vertex, icoMap.vertexDegree v = 5) ∧
      (∀ d₁ d₂ : icoMap.D, icoMap.vertexOf d₁ = icoMap.vertexOf d₂ ↔ icoVOf d₁ = icoVOf d₂) :=
  polyBase_props 20 12 5 icoEdgeRev isPerfectMatching_icoEdgeRev icoVOf icoRep icoKStep icoSteps
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `icoMap` is connected. -/
@[simp] theorem isConnected_icoMap : icoMap.IsConnected := icoMap_props.1

/-- `icoMap` is a triangulation. -/
@[simp] theorem isTriangulation_icoMap : icoMap.IsTriangulation := icoMap_props.2.1

/-- `icoMap` has `12` vertices. -/
@[simp] theorem vertexCount_icoMap : icoMap.vertexCount = 12 := icoMap_props.2.2.1

/-- Every vertex of `icoMap` has degree `5`. -/
@[simp] theorem vertexDegree_icoMap (v : icoMap.Vertex) : icoMap.vertexDegree v = 5 :=
  icoMap_props.2.2.2.1 v

/-- `icoMap` has genus `0`. -/
@[simp] theorem genus_icoMap : icoMap.genus = 0 :=
  genus_zero_of_regular_triangulation isConnected_icoMap isTriangulation_icoMap
    vertexCount_icoMap vertexDegree_icoMap (by norm_num)

/-- `icoMap` is a connected `5`-regular triangulation on `12` vertices of genus `0`. -/
theorem icoMap_regular_triangulation :
    icoMap.IsConnected ∧ icoMap.IsTriangulation ∧ icoMap.vertexCount = 12 ∧
      (∀ v : icoMap.Vertex, icoMap.vertexDegree v = 5) ∧ icoMap.genus = 0 :=
  ⟨isConnected_icoMap, isTriangulation_icoMap, vertexCount_icoMap, vertexDegree_icoMap,
    genus_icoMap⟩

/-- `icoMap` admits four vertex-disjoint triangular faces whose `12` boundary corners partition all
`12` vertices of `icoMap`. -/
theorem icoMap_four_face_basis :
    ∃ F : Fin 4 → icoMap.D,
      (Pairwise fun i j ↦ icoMap.faceOf (F i) ≠ icoMap.faceOf (F j)) ∧
      (∀ i : Fin 4, icoMap.faceDegree (icoMap.faceOf (F i)) = 3) ∧
      Function.Injective (fun p : Fin 4 × Fin 3 ↦
        icoMap.vertexOf ((icoMap.facePerm ^ p.2.1) (F p.1))) := by
  obtain ⟨_, ht, _, _, hviff⟩ := icoMap_props
  let F : Fin 4 → Fin 60 := ![0, 21, 39, 45]
  have hfp : icoMap.facePerm = polyFacePerm 20 := facePerm_ofFaceEdgeRev _ _ _ _
  have hfdisj : Pairwise fun i j ↦ icoMap.faceOf (F i) ≠ icoMap.faceOf (F j) := by
    intro i j hij
    change (ofFaceEdgeRev (Fin (3 * 20)) (polyFacePerm 20) icoEdgeRev
      isPerfectMatching_icoEdgeRev).faceOf (F i) ≠ _
    exact faceOf_ne_of_div_three_ne (F := 20) icoEdgeRev isPerfectMatching_icoEdgeRev
      (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
  have hinjV : Function.Injective (fun p : Fin 4 × Fin 3 ↦
      icoVOf ((polyFacePerm 20 ^ p.2.1) (F p.1))) := by decide
  have h12 : Function.Injective (fun p : Fin 4 × Fin 3 ↦
      icoMap.vertexOf ((icoMap.facePerm ^ p.2.1) (F p.1))) := fun p q hpq ↦ by
    rw [hfp] at hpq
    exact hinjV ((hviff _ _).mp hpq)
  exact ⟨F, hfdisj, fun i ↦ (icoMap.isTriangulation_iff.mp ht) _, h12⟩

end PlatonicConstructions

end RibbonGraphTriangulation
