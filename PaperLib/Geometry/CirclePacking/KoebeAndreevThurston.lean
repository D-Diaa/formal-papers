module

public import PaperLib.Geometry.CirclePacking.Mobius
import PaperLib.Geometry.Packing.PerronPackingRadii
import PaperLib.Geometry.Packing.DevelopingPackingExistence
import PaperLib.Geometry.Packing.OrientedPackingRigidity
import PaperLib.Geometry.Packing.CirclePackingInterstices

/-!
# The Koebe--Andreev--Thurston Circle Packing Theorem and Canonical Rooted Packings

Formalizes the Koebe--Andreev--Thurston circle packing theorem for finite planar triangulations
with boundary in the open unit disk $\mathbb{D}$, its canonical rooted-packing interface, and
explicit base-case and hypothesis-sharpness witnesses:

1. **Base case (`tetraPlanarMap`)**: constructs the explicit counterclockwise combinatorial planar
   map on $K_4 = \top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,4)$ with outer dart `(1, 2)`,
   proving `tetra_isTriangulationWithBoundary`, `tetra_isRootedTriangulationWithBoundary`,
   `tetra_respectsPlanarMapOrientation`, and `tetra_isOrientedRootedTriangulationPacking`.
2. **Hypothesis-sharpness counterexamples**:
   - Dropping `2`-vertex-connectivity: `not_isVertexConnected_two_completeGraph_fin2` paired with
     `not_isTriangulationDiskPacking_twoVertex` shows $K_2$ fails both $2$-connectivity and
     triangulation disk packing.
   - Dropping counterclockwise orientation (`RespectsPlanarMapOrientation`): the complex-conjugate
     reflection `tetraConjCenter` of `tetraCenter` still satisfies `IsRootedTriangulationPacking`
     on $K_4$ (`tetraConj_isRootedTriangulationPacking`), yet is not related to `tetraCenter` by
     any rotation (`not_exists_rotate_tetraConj`) and fails `RespectsPlanarMapOrientation`
     (`not_respectsPlanarMapOrientation_tetraConj`), showing orientation is essential for
     Möbius/rotation uniqueness.
3. **Canonical Koebe--Andreev--Thurston theorem (`koebe_andreev_thurston_disk_packing`)**:
   for every finite combinatorial triangulation with boundary `(M, d_out)`
   (`IsTriangulationWithBoundary M d_out`), proves:
   - existence of an oriented triangulation disk packing `(c, r)` in $\mathbb{D}$;
   - uniqueness up to a disk Möbius automorphism `diskMobius θ w` ($\|w\| < 1$); and
   - for every interior root $\rho$ (`¬ SimpleGraph.onOuter M d_out ρ`), existence of an oriented
     rooted triangulation packing with $c(\rho) = 0$ and the half-plane interstice property for
     every oriented triangulation disk packing centered at $\rho$.
4. **Canonical rooted-packing interface**:
   proves rotation uniqueness for rooted packings
   (`eq_rotate_of_isOrientedRootedTriangulationPacking`), defines canonical centers
   `canonicalRootedPackingCenter` and radii `canonicalRootedPackingRadius` for any
   `IsRootedTriangulationWithBoundary M d_out ρ`, and establishes that every oriented rooted
   triangulation packing shares the exact same radii (`canonicalRootedPackingRadius_eq_of_packing`)
   and rotated centers (`canonicalRootedPackingCenter_eq_rotate_of_packing`).

## Main definitions

* `PlanarPacking.tetraRotFun`, `PlanarPacking.tetraRotInvFun`, `PlanarPacking.tetraRotPerm`,
  `PlanarPacking.tetraPlanarMap`, `PlanarPacking.tetraOuterDart`: explicit counterclockwise
  combinatorial planar map on $K_4$ with outer dart `(1, 2)`.
* `PlanarPacking.tetraConjCenter`: complex-conjugate reflection of the tetrahedral packing centers.
* `PlanarPacking.canonicalRootedPackingCenter`, `PlanarPacking.canonicalRootedPackingRadius`:
  canonical centers (unique up to rotation) and canonical Euclidean radii of the rooted unit-disk
  circle packing of a finite rooted triangulation with boundary.

## Main results

* `PlanarPacking.tetra_onOuter_iff`, `PlanarPacking.tetra_outerSet_eq`,
  `PlanarPacking.isVertexConnected_two_completeGraph_fin4`,
  `PlanarPacking.tetra_isTriangulationWithBoundary`,
  `PlanarPacking.tetra_isRootedTriangulationWithBoundary`,
  `PlanarPacking.tetra_respectsPlanarMapOrientation`,
  `PlanarPacking.tetra_isOrientedRootedTriangulationPacking`: base-case tetrahedral realization.
* `PlanarPacking.not_isVertexConnected_two_completeGraph_fin2`,
  `PlanarPacking.tetraConjCenter_zero`, `PlanarPacking.tetraConj_isRootedTriangulationPacking`,
  `PlanarPacking.not_exists_rotate_tetraConj`,
  `PlanarPacking.not_respectsPlanarMapOrientation_tetraConj`: hypothesis-sharpness counterexamples.
* `PlanarPacking.koebe_andreev_thurston_disk_packing`: the Koebe--Andreev--Thurston circle packing
  theorem for finite triangulations with boundary in $\mathbb{D}$.
* `PlanarPacking.eq_rotate_of_isOrientedRootedTriangulationPacking`,
  `PlanarPacking.exists_orientedRootedTriangulationPacking`,
  `PlanarPacking.canonicalRootedPacking_isOrientedRootedTriangulationPacking`,
  `PlanarPacking.canonicalRootedPacking_isRootedTriangulationPacking`,
  `PlanarPacking.canonicalRootedPackingRadius_eq_of_packing`,
  `PlanarPacking.canonicalRootedPackingCenter_eq_rotate_of_packing`,
  `PlanarPacking.canonicalRootedPackingRadius_tetra`: rotation uniqueness and canonical rooted
  packing invariants.

## References

* P. Koebe (1936), *Kontaktprobleme der konformen Abbildung*, *Berichte über die Verhandlungen der
  Sächsischen Akademie der Wissenschaften zu Leipzig, Mathematisch-Physische Klasse* **88**,
  141--164.
* E. M. Andreev (1970), *On convex polyhedra in Lobačevskiĭ spaces*, *Mathematics of the
  USSR-Sbornik* **10**, no. 3, 413--440 (DOI: `10.1070/SM1970v010n03ABEH001677`).
* W. P. Thurston (1978--1980), *The Geometry and Topology of Three-Manifolds*, Princeton
  University lecture notes, Chapter 13 (§13.6--13.7, Theorem 13.6.2; published in *Collected Works
  of William P. Thurston with Commentary*, Vol. IV, American Mathematical Society, 2022).
* B. Rodin and D. Sullivan (1987), *The convergence of circle packings to the Riemann mapping*,
  *Journal of Differential Geometry* **26**, no. 2, 349--360 (DOI: `10.4310/jdg/1214441375`).
* C. R. Collins and K. Stephenson (2003), *A circle packing algorithm*, *Computational Geometry*
  **25**, no. 3, 233--256 (DOI: `10.1016/S0925-7721(02)00099-8`).
* K. Stephenson (2005), *Introduction to Circle Packing: The Theory of Discrete Analytic
  Functions*, Cambridge University Press, Chapter 6, Theorem 6.3 and Corollary 6.4
  (ISBN `978-0-521-82356-2`, zbMATH `1074.52008`).
* A. F. Beardon (1983), *The Geometry of Discrete Groups*, Graduate Texts in Mathematics **91**,
  Springer-Verlag, New York (DOI: `10.1007/978-1-4612-1146-4`).
-/

public section

open Equiv Equiv.Perm

namespace PlanarPacking

/-! ### 1. Base Case: Explicit Counterclockwise Planar Map on $K_4$ -/

section TetraPlanarMap

/-- Explicit counterclockwise cyclic successor function on darts of $K_4 = \top$ on `Fin 4`. -/
@[expose] def tetraRotFun (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 2 => 0 | 1, 0 => 3 | 1, 3 => 2
  | 2, 3 => 0 | 2, 0 => 1 | 2, 1 => 3
  | 3, 1 => 0 | 3, 0 => 2 | 3, 2 => 1
  | _, _ => v

/-- Inverse of `tetraRotFun` on darts of $K_4 = \top$ on `Fin 4`. -/
@[expose] def tetraRotInvFun (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3
  | 1, 0 => 2 | 1, 3 => 0 | 1, 2 => 3
  | 2, 0 => 3 | 2, 1 => 0 | 2, 3 => 1
  | 3, 0 => 1 | 3, 2 => 0 | 3, 1 => 2
  | _, _ => v

private def tetraFaceId (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 1, 2 => 0 | 2, 3 => 0 | 3, 1 => 0
  | 0, 1 => 1 | 1, 3 => 1 | 3, 0 => 1
  | 0, 2 => 2 | 2, 1 => 2 | 1, 0 => 2
  | 0, 3 => 3 | 3, 2 => 3 | 2, 0 => 3
  | _, _ => 0

/-- Counterclockwise rotation permutation on the darts of $K_4 = \top$ on `Fin 4`. -/
@[expose] def tetraRotPerm : Perm (⊤ : SimpleGraph (Fin 4)).Dart where
  toFun d := ⟨(d.fst, tetraRotFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp [tetraRotFun] at h ⊢⟩
  invFun d := ⟨(d.fst, tetraRotInvFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp [tetraRotInvFun] at h ⊢⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply SimpleGraph.Dart.ext
    fin_cases u <;> fin_cases v <;> simp [tetraRotFun, tetraRotInvFun] at h ⊢
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply SimpleGraph.Dart.ext
    fin_cases u <;> fin_cases v <;> simp [tetraRotFun, tetraRotInvFun] at h ⊢

private lemma tetraPlanarMap_rot_fst (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (tetraRotPerm d).fst = d.fst := rfl

private lemma tetraPlanarMap_rot_sameCycle :
    ∀ d₁ d₂ : (⊤ : SimpleGraph (Fin 4)).Dart, d₁.fst = d₂.fst → tetraRotPerm.SameCycle d₁ d₂ := by
  rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hfst
  dsimp at hfst; subst hfst
  fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp at h₁ h₂
  all_goals first
    | exact ⟨0, rfl⟩
    | exact ⟨1, by apply SimpleGraph.Dart.ext; rfl⟩
    | exact ⟨2, by apply SimpleGraph.Dart.ext; rfl⟩

private lemma tetraPlanarMap_euler :
    TauCeti.orbitCount tetraRotPerm +
      TauCeti.orbitCount (⊤ : SimpleGraph (Fin 4)).dartSymmPerm +
      TauCeti.orbitCount ((⊤ : SimpleGraph (Fin 4)).dartSymmPerm * tetraRotPerm) =
      Nat.card (⊤ : SimpleGraph (Fin 4)).Dart + 2 := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hrot_fst : ∀ d : G.Dart, (tetraRotPerm d).fst = d.fst := fun _ ↦ rfl
  have hcard : Fintype.card G.Dart = 12 := by decide
  have hE : TauCeti.orbitCount G.dartSymmPerm = 6 := by
    have hpm := (G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, hcard] at hpm
    omega
  have hV : TauCeti.orbitCount tetraRotPerm = 4 := by
    let φ : Quotient (SameCycle.setoid tetraRotPerm) → Fin 4 :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        have hz : ∀ (m : ℤ) (d : G.Dart), ((tetraRotPerm ^ m) d).fst = d.fst := fun m ↦
          Int.induction_on m (fun d ↦ by simp)
            (fun _ ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hrot_fst])
            (fun _ ih d ↦ by
              rw [zpow_sub_one, Perm.mul_apply, ih]
              simpa using (hrot_fst (tetraRotPerm⁻¹ d)).symm)
        rw [← hk, hz]
    have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (tetraPlanarMap_rot_sameCycle d₁ d₂ h)
    have hsurj : Function.Surjective φ := fun u ↦ by
      fin_cases u
      · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(2, 0), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(3, 0), by decide⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_fin]
  have hF : TauCeti.orbitCount (G.dartSymmPerm * tetraRotPerm) = 4 := by
    rw [TauCeti.orbitCount_mul_comm]
    let fperm := tetraRotPerm * G.dartSymmPerm
    have hinv_id : ∀ d : G.Dart,
        tetraFaceId (fperm d).fst (fperm d).snd = tetraFaceId d.fst d.snd := by
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;> simp at h <;> rfl
    have hinv_zpow : ∀ (m : ℤ) (d : G.Dart),
        tetraFaceId ((fperm ^ m) d).fst ((fperm ^ m) d).snd = tetraFaceId d.fst d.snd := fun m ↦
      Int.induction_on m (fun d ↦ by simp)
        (fun _ ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hinv_id])
        (fun _ ih d ↦ by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          simpa using (hinv_id (fperm⁻¹ d)).symm)
    have hsameF : ∀ d₁ d₂ : G.Dart,
        tetraFaceId d₁.fst d₁.snd = tetraFaceId d₂.fst d₂.snd → fperm.SameCycle d₁ d₂ := by
      rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hid
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
        simp [tetraFaceId] at h₁ h₂ hid
      all_goals first
        | exact ⟨0, rfl⟩
        | exact ⟨1, by apply SimpleGraph.Dart.ext; rfl⟩
        | exact ⟨2, by apply SimpleGraph.Dart.ext; rfl⟩
    let ψ : Quotient (SameCycle.setoid fperm) → Fin 4 :=
      Quotient.lift (fun d : G.Dart ↦ tetraFaceId d.fst d.snd) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        rw [← hk, hinv_zpow]
    have hinj : Function.Injective ψ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsameF d₁ d₂ h)
    have hsurj : Function.Surjective ψ := fun i ↦ by
      fin_cases i
      · exact ⟨Quotient.mk _ ⟨(1, 2), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(0, 2), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(0, 3), by decide⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩), Nat.card_fin]
  rw [hV, hE, hF, Nat.card_eq_fintype_card, hcard]

/-- Explicit counterclockwise combinatorial planar map on
$K_4 = \top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,4)$ realizing the tetrahedral circle packing
`(tetraCenter, tetraRadius)` with outer cycle `(1, 2) → (2, 3) → (3, 1)`. -/
@[expose] def tetraPlanarMap : SimpleGraph.PlanarMap (⊤ : SimpleGraph (Fin 4)) where
  rot := tetraRotPerm
  rot_fst := by exact tetraPlanarMap_rot_fst
  sameCycle_of_fst_eq := by exact tetraPlanarMap_rot_sameCycle
  euler_eq_two := by exact_mod_cast tetraPlanarMap_euler

/-- Reference outer-face dart `(1, 2)` of `tetraPlanarMap`. -/
@[expose] def tetraOuterDart : (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(1, 2), by decide⟩

private lemma tetraPlanarMap_rot_eq : tetraPlanarMap.rot = tetraRotPerm := rfl

private lemma tetraPlanarMap_facePerm_eq :
    tetraPlanarMap.facePerm = tetraRotPerm * (⊤ : SimpleGraph (Fin 4)).dartSymmPerm := rfl

private lemma tetraPlanarMap_facePerm_pow_three (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (tetraPlanarMap.facePerm ^ 3) d = d := by
  rw [tetraPlanarMap_facePerm_eq]
  rcases d with ⟨⟨u, v⟩, h⟩
  apply SimpleGraph.Dart.ext
  fin_cases u <;> fin_cases v <;> simp at h <;> rfl

private lemma tetraPlanarMap_sameFace_outer_iff (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    tetraPlanarMap.SameFace tetraOuterDart d ↔ tetraFaceId d.fst d.snd = 0 := by
  have hinv_id : ∀ x : (⊤ : SimpleGraph (Fin 4)).Dart,
      tetraFaceId (tetraPlanarMap.facePerm x).fst (tetraPlanarMap.facePerm x).snd =
        tetraFaceId x.fst x.snd := by
    rw [tetraPlanarMap_facePerm_eq]
    rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp at h <;> rfl
  have hinv_zpow : ∀ (m : ℤ) (x : (⊤ : SimpleGraph (Fin 4)).Dart),
      tetraFaceId ((tetraPlanarMap.facePerm ^ m) x).fst ((tetraPlanarMap.facePerm ^ m) x).snd =
        tetraFaceId x.fst x.snd := fun m ↦
    Int.induction_on m (fun x ↦ by simp)
      (fun _ ih x ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hinv_id])
      (fun _ ih x ↦ by
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa using (hinv_id (tetraPlanarMap.facePerm⁻¹ x)).symm)
  constructor
  · rintro ⟨k, rfl⟩
    rw [hinv_zpow]
    rfl
  · rintro hid
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp [tetraFaceId] at h hid
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      rw [tetraPlanarMap_facePerm_eq]
      apply SimpleGraph.Dart.ext
      rfl
    · refine ⟨2, ?_⟩
      rw [tetraPlanarMap_facePerm_eq]
      apply SimpleGraph.Dart.ext
      rfl

/-- The outer-face vertices of `(tetraPlanarMap, tetraOuterDart)` are precisely `{1, 2, 3}`, i.e.
`v ≠ 0`. -/
theorem tetra_onOuter_iff (v : Fin 4) :
    SimpleGraph.onOuter tetraPlanarMap tetraOuterDart v ↔ v ≠ 0 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hid := (tetraPlanarMap_sameFace_outer_iff d).mp hd
    rcases d with ⟨⟨u, w⟩, h⟩
    fin_cases u <;> fin_cases w <;> simp [tetraFaceId] at h hid ⊢
  · intro hv
    fin_cases v
    · contradiction
    · exact ⟨⟨(1, 2), by decide⟩, (tetraPlanarMap_sameFace_outer_iff _).mpr rfl, rfl⟩
    · exact ⟨⟨(2, 3), by decide⟩, (tetraPlanarMap_sameFace_outer_iff _).mpr rfl, rfl⟩
    · exact ⟨⟨(3, 1), by decide⟩, (tetraPlanarMap_sameFace_outer_iff _).mpr rfl, rfl⟩

/-- The outer-face vertex set of `(tetraPlanarMap, tetraOuterDart)` equals `{v : Fin 4 | v ≠ 0}`. -/
theorem tetra_outerSet_eq :
    {v : Fin 4 | SimpleGraph.onOuter tetraPlanarMap tetraOuterDart v} = {v : Fin 4 | v ≠ 0} := by
  ext v
  exact tetra_onOuter_iff v

/-- The complete graph $K_4$ is `2`-vertex-connected. -/
theorem isVertexConnected_two_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_two_iff_card]
  refine ⟨by decide, fun w ↦ ?_⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b ↦ ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable (by simpa [Subtype.ext_iff] using hab)
  · fin_cases w
    · exact ⟨⟨1, by decide⟩⟩
    · exact ⟨⟨0, by decide⟩⟩
    · exact ⟨⟨0, by decide⟩⟩
    · exact ⟨⟨0, by decide⟩⟩

/-- `(tetraPlanarMap, tetraOuterDart)` is a combinatorial triangulation with boundary. -/
theorem tetra_isTriangulationWithBoundary :
    IsTriangulationWithBoundary tetraPlanarMap tetraOuterDart where
  isVertexConnected_two := isVertexConnected_two_completeGraph_fin4
  inner_face_triangle d _ := tetraPlanarMap_facePerm_pow_three d

/-- `(tetraPlanarMap, tetraOuterDart, 0)` is a combinatorial rooted triangulation with boundary. -/
theorem tetra_isRootedTriangulationWithBoundary :
    IsRootedTriangulationWithBoundary tetraPlanarMap tetraOuterDart 0 where
  toIsTriangulationWithBoundary := tetra_isTriangulationWithBoundary
  root_not_onOuter := by rw [tetra_onOuter_iff]; decide

/-! Exact `ccwAngle` computations for `tetraCenter` and `tetraUnitDir`. -/

private lemma arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < Complex.arg z := by
  have hnonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr h.le
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have him : z.im = 0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
  linarith

private lemma ccwAngle_eq_arg_of_im_pos {z₁ z₂ : ℂ} (h : 0 < (z₂ / z₁).im) :
    ccwAngle z₁ z₂ = Complex.arg (z₂ / z₁) := by
  rw [ccwAngle_def, ite_eq_left_iff.mpr fun hn ↦ absurd (arg_pos_of_im_pos h).le hn]

private lemma ccwAngle_eq_arg_add_two_pi_of_im_neg {z₁ z₂ : ℂ} (h : (z₂ / z₁).im < 0) :
    ccwAngle z₁ z₂ = Complex.arg (z₂ / z₁) + 2 * Real.pi := by
  rw [ccwAngle_def,
    ite_eq_right_iff.mpr fun hp ↦ absurd (Complex.arg_neg_iff.mpr h) (not_lt.mpr hp)]

private lemma ccwAngle_lt_of_im_pos_of_im_neg {z₁ z₂ z₃ : ℂ}
    (h₂ : 0 < (z₂ / z₁).im) (h₃ : (z₃ / z₁).im < 0) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  rw [ccwAngle_eq_arg_of_im_pos h₂, ccwAngle_eq_arg_add_two_pi_of_im_neg h₃]
  linarith [Complex.arg_le_pi (z₂ / z₁), Complex.neg_pi_lt_arg (z₃ / z₁)]

private lemma ccwAngle_lt_of_im_pos_of_im_pos {z₁ z₂ z₃ : ℂ}
    (h₂ : 0 < (z₂ / z₁).im) (h₃ : 0 < (z₃ / z₁).im)
    (hcot : (z₃ / z₁).re / (z₃ / z₁).im < (z₂ / z₁).re / (z₂ / z₁).im) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  rw [ccwAngle_eq_arg_of_im_pos h₂, ccwAngle_eq_arg_of_im_pos h₃]
  have ha₂ : 0 < Complex.arg (z₂ / z₁) ∧ Complex.arg (z₂ / z₁) < Real.pi :=
    ⟨arg_pos_of_im_pos h₂,
      lt_of_le_of_ne (Complex.arg_le_pi _) fun heq ↦ by
        have him : (z₂ / z₁).im = 0 := (Complex.arg_eq_pi_iff.mp heq).2
        linarith⟩
  have ha₃ : 0 < Complex.arg (z₃ / z₁) ∧ Complex.arg (z₃ / z₁) < Real.pi :=
    ⟨arg_pos_of_im_pos h₃,
      lt_of_le_of_ne (Complex.arg_le_pi _) fun heq ↦ by
        have him : (z₃ / z₁).im = 0 := (Complex.arg_eq_pi_iff.mp heq).2
        linarith⟩
  have hcos_div_sin : ∀ z : ℂ, 0 < z.im →
      Real.cos (Complex.arg z) / Real.sin (Complex.arg z) = z.re / z.im := fun z hz ↦ by
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by simp [h0] at hz
    rw [Complex.cos_arg (fun h0 ↦ by simp [h0] at hz), Complex.sin_arg]
    field_simp [hnorm]
  rw [← hcos_div_sin _ h₂, ← hcos_div_sin _ h₃] at hcot
  by_contra hle
  push Not at hle
  have hsin₂ : 0 < Real.sin (Complex.arg (z₂ / z₁)) := Real.sin_pos_of_pos_of_lt_pi ha₂.1 ha₂.2
  have hsin₃ : 0 < Real.sin (Complex.arg (z₃ / z₁)) := Real.sin_pos_of_pos_of_lt_pi ha₃.1 ha₃.2
  have hsub_nonneg : 0 ≤ Complex.arg (z₂ / z₁) - Complex.arg (z₃ / z₁) := sub_nonneg.mpr hle
  have hsub_lt_pi : Complex.arg (z₂ / z₁) - Complex.arg (z₃ / z₁) < Real.pi := by linarith
  have hsin_sub : 0 ≤ Real.sin (Complex.arg (z₂ / z₁) - Complex.arg (z₃ / z₁)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hsub_nonneg hsub_lt_pi.le
  rw [Real.sin_sub] at hsin_sub
  rw [div_lt_div_iff₀ hsin₃ hsin₂] at hcot
  linarith

private lemma ccwAngle_lt_of_im_neg_of_im_neg {z₁ z₂ z₃ : ℂ}
    (h₂ : (z₂ / z₁).im < 0) (h₃ : (z₃ / z₁).im < 0)
    (hcot : (z₃ / z₁).re / (z₃ / z₁).im < (z₂ / z₁).re / (z₂ / z₁).im) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  rw [ccwAngle_eq_arg_add_two_pi_of_im_neg h₂, ccwAngle_eq_arg_add_two_pi_of_im_neg h₃]
  have ha₂ : -Real.pi < Complex.arg (z₂ / z₁) ∧ Complex.arg (z₂ / z₁) < 0 :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr h₂⟩
  have ha₃ : -Real.pi < Complex.arg (z₃ / z₁) ∧ Complex.arg (z₃ / z₁) < 0 :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr h₃⟩
  have hcos_div_sin : ∀ z : ℂ, z.im < 0 →
      Real.cos (Complex.arg z) / Real.sin (Complex.arg z) = z.re / z.im := fun z hz ↦ by
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by simp [h0] at hz
    rw [Complex.cos_arg (fun h0 ↦ by simp [h0] at hz), Complex.sin_arg]
    field_simp [hnorm]
  rw [← hcos_div_sin _ h₂, ← hcos_div_sin _ h₃] at hcot
  have hlt : Complex.arg (z₂ / z₁) < Complex.arg (z₃ / z₁) := by
    by_contra hle
    push Not at hle
    have hsin₂ : Real.sin (Complex.arg (z₂ / z₁)) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ha₂.2)
        (by linarith : -Complex.arg (z₂ / z₁) < Real.pi)
      rwa [Real.sin_neg, neg_pos] at this
    have hsin₃ : Real.sin (Complex.arg (z₃ / z₁)) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ha₃.2)
        (by linarith : -Complex.arg (z₃ / z₁) < Real.pi)
      rwa [Real.sin_neg, neg_pos] at this
    have hsub_nonneg : 0 ≤ Complex.arg (z₂ / z₁) - Complex.arg (z₃ / z₁) := sub_nonneg.mpr hle
    have hsub_lt_pi : Complex.arg (z₂ / z₁) - Complex.arg (z₃ / z₁) < Real.pi := by linarith
    have hsin_sub : 0 ≤ Real.sin (Complex.arg (z₂ / z₁) - Complex.arg (z₃ / z₁)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hsub_nonneg hsub_lt_pi.le
    rw [Real.sin_sub] at hsin_sub
    have hprod_pos : 0 < Real.sin (Complex.arg (z₂ / z₁)) * Real.sin (Complex.arg (z₃ / z₁)) :=
      mul_pos_of_neg_of_neg hsin₂ hsin₃
    have hmul := mul_lt_mul_of_pos_right hcot hprod_pos
    have hL : Real.cos (Complex.arg (z₃ / z₁)) / Real.sin (Complex.arg (z₃ / z₁)) *
        (Real.sin (Complex.arg (z₂ / z₁)) * Real.sin (Complex.arg (z₃ / z₁))) =
        Real.sin (Complex.arg (z₂ / z₁)) * Real.cos (Complex.arg (z₃ / z₁)) := by
      field_simp [hsin₃.ne]
    have hR : Real.cos (Complex.arg (z₂ / z₁)) / Real.sin (Complex.arg (z₂ / z₁)) *
        (Real.sin (Complex.arg (z₂ / z₁)) * Real.sin (Complex.arg (z₃ / z₁))) =
        Real.cos (Complex.arg (z₂ / z₁)) * Real.sin (Complex.arg (z₃ / z₁)) := by
      field_simp [hsin₂.ne]
    rw [hL, hR] at hmul
    linarith
  linarith

private lemma div_re_eq (z₁ z₂ : ℂ) :
    (z₂ / z₁).re = (z₂.re * z₁.re + z₂.im * z₁.im) / Complex.normSq z₁ := by
  rw [Complex.div_re]; ring

private lemma div_im_eq (z₁ z₂ : ℂ) :
    (z₂ / z₁).im = (z₂.im * z₁.re - z₂.re * z₁.im) / Complex.normSq z₁ := by
  rw [Complex.div_im]; ring

private lemma ccwAngle_lt_of_cross {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ≠ 0)
    (h12 : 0 < z₁.re * z₂.im - z₁.im * z₂.re)
    (h31 : 0 < z₃.re * z₁.im - z₃.im * z₁.re) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  have hns₁ : 0 < Complex.normSq z₁ := Complex.normSq_pos.mpr hz₁
  have him₂ : 0 < (z₂ / z₁).im := by
    rw [div_im_eq]; exact div_pos (by linarith) hns₁
  have him₃ : (z₃ / z₁).im < 0 := by
    rw [div_im_eq]; exact div_neg_of_neg_of_pos (by linarith) hns₁
  exact ccwAngle_lt_of_im_pos_of_im_neg him₂ him₃

private lemma ccwAngle_lt_of_pos_cone {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ≠ 0)
    (h12 : 0 < z₁.re * z₂.im - z₁.im * z₂.re)
    (h13 : 0 < z₁.re * z₃.im - z₁.im * z₃.re)
    (h23 : 0 < z₂.re * z₃.im - z₂.im * z₃.re) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  have hns₁ : 0 < Complex.normSq z₁ := Complex.normSq_pos.mpr hz₁
  have him₂ : 0 < (z₂ / z₁).im := by
    rw [div_im_eq]; exact div_pos (by linarith) hns₁
  have him₃ : 0 < (z₃ / z₁).im := by
    rw [div_im_eq]; exact div_pos (by linarith) hns₁
  refine ccwAngle_lt_of_im_pos_of_im_pos him₂ him₃ ?_
  rw [div_re_eq, div_im_eq, div_re_eq, div_im_eq,
    div_div_div_cancel_right₀ hns₁.ne', div_div_div_cancel_right₀ hns₁.ne',
    div_lt_div_iff₀ (by linarith) (by linarith)]
  have hident :
      (z₃.re * z₁.re + z₃.im * z₁.im) * (z₂.im * z₁.re - z₂.re * z₁.im) -
        (z₂.re * z₁.re + z₂.im * z₁.im) * (z₃.im * z₁.re - z₃.re * z₁.im) =
      -(Complex.normSq z₁ * (z₂.re * z₃.im - z₂.im * z₃.re)) := by
    rw [Complex.normSq_apply]; ring
  nlinarith

private lemma ccwAngle_lt_of_neg_cone {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ≠ 0)
    (h12 : z₁.re * z₂.im - z₁.im * z₂.re < 0)
    (h13 : z₁.re * z₃.im - z₁.im * z₃.re < 0)
    (h23 : 0 < z₂.re * z₃.im - z₂.im * z₃.re) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  have hns₁ : 0 < Complex.normSq z₁ := Complex.normSq_pos.mpr hz₁
  have him₂ : (z₂ / z₁).im < 0 := by
    rw [div_im_eq]; exact div_neg_of_neg_of_pos (by linarith) hns₁
  have him₃ : (z₃ / z₁).im < 0 := by
    rw [div_im_eq]; exact div_neg_of_neg_of_pos (by linarith) hns₁
  refine ccwAngle_lt_of_im_neg_of_im_neg him₂ him₃ ?_
  rw [div_re_eq, div_im_eq, div_re_eq, div_im_eq,
    div_div_div_cancel_right₀ hns₁.ne', div_div_div_cancel_right₀ hns₁.ne']
  have hden₂ : z₂.im * z₁.re - z₂.re * z₁.im < 0 := by linarith
  have hden₃ : z₃.im * z₁.re - z₃.re * z₁.im < 0 := by linarith
  have hprod : 0 < (z₂.im * z₁.re - z₂.re * z₁.im) * (z₃.im * z₁.re - z₃.re * z₁.im) :=
    mul_pos_of_neg_of_neg hden₂ hden₃
  have hident :
      (z₂.re * z₁.re + z₂.im * z₁.im) * (z₃.im * z₁.re - z₃.re * z₁.im) -
        (z₃.re * z₁.re + z₃.im * z₁.im) * (z₂.im * z₁.re - z₂.re * z₁.im) =
      Complex.normSq z₁ * (z₂.re * z₃.im - z₂.im * z₃.re) := by
    rw [Complex.normSq_apply]; ring
  rw [← sub_pos]
  have hsub : (z₂.re * z₁.re + z₂.im * z₁.im) / (z₂.im * z₁.re - z₂.re * z₁.im) -
      (z₃.re * z₁.re + z₃.im * z₁.im) / (z₃.im * z₁.re - z₃.re * z₁.im) =
      ((z₂.re * z₁.re + z₂.im * z₁.im) * (z₃.im * z₁.re - z₃.re * z₁.im) -
        (z₃.re * z₁.re + z₃.im * z₁.im) * (z₂.im * z₁.re - z₂.re * z₁.im)) /
        ((z₂.im * z₁.re - z₂.re * z₁.im) * (z₃.im * z₁.re - z₃.re * z₁.im)) := by
    rw [div_sub_div _ _ hden₂.ne hden₃.ne]
    ring
  rw [hsub, hident]
  exact div_pos (mul_pos hns₁ h23) hprod

private lemma ccwAngle_lt_of_tetraUnitDir_cross {z₁ z₂ z₃ : ℂ}
    (h1 : z₁ ≠ 0)
    (hcase : (0 < z₁.re * z₂.im - z₁.im * z₂.re ∧ 0 < z₃.re * z₁.im - z₃.im * z₁.re) ∨
      (0 < z₁.re * z₂.im - z₁.im * z₂.re ∧ 0 < z₁.re * z₃.im - z₁.im * z₃.re ∧
        0 < z₂.re * z₃.im - z₂.im * z₃.re) ∨
      (z₁.re * z₂.im - z₁.im * z₂.re < 0 ∧ z₁.re * z₃.im - z₁.im * z₃.re < 0 ∧
        0 < z₂.re * z₃.im - z₂.im * z₃.re)) :
    ccwAngle z₁ z₂ < ccwAngle z₁ z₃ := by
  rcases hcase with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ccwAngle_lt_of_cross h1 a b
  · exact ccwAngle_lt_of_pos_cone h1 a b c
  · exact ccwAngle_lt_of_neg_cone h1 a b c

private lemma tetraPlanarMap_rot_snd (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (tetraPlanarMap.rot d).snd = tetraRotFun d.fst d.snd := by
  rw [tetraPlanarMap_rot_eq]
  rfl

private lemma ccwAngle_tetraUnitDir_sub_lt (u v w x : Fin 4)
    (hv : v ≠ u) (hw : w = tetraRotFun u v) (hx : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    ccwAngle (tetraUnitDir v - tetraUnitDir u) (tetraUnitDir w - tetraUnitDir u) <
      ccwAngle (tetraUnitDir v - tetraUnitDir u) (tetraUnitDir x - tetraUnitDir u) := by
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  subst hw
  fin_cases u <;> fin_cases v <;> fin_cases x <;>
    simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
      not_true_eq_false, tetraRotFun] at hv hx hxv hxw ⊢
  all_goals
    apply ccwAngle_lt_of_tetraUnitDir_cross
    · intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [tetraUnitDir_zero, tetraUnitDir_one, tetraUnitDir_two, tetraUnitDir_three,
        Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
        Complex.one_re, Complex.one_im] at hre him
      nlinarith
    · simp only [tetraUnitDir_zero, tetraUnitDir_one, tetraUnitDir_two, tetraUnitDir_three,
        Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
        Complex.one_re, Complex.one_im]
      first
        | exact Or.inl ⟨by nlinarith, by nlinarith⟩
        | exact Or.inr (Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩)
        | exact Or.inr (Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩)

private lemma unitDir_tetraCenter_of_ne_zero {v : Fin 4} (hv : v ≠ 0) :
    unitDir (tetraCenter v) = tetraUnitDir v := by
  have hd : 0 < 4 - 2 * Real.sqrt 3 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hc : tetraCenter v ≠ 0 :=
    tetra_rootedDiskCirclePacking.center_ne_zero_of_ne hv
  rw [unitDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), tetraCenter_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hd.le, norm_tetraUnitDir_of_ne_zero hv, mul_one,
    mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')]

/-- The tetrahedral circle packing `(tetraCenter, tetraRadius)` respects the counterclockwise
orientation of `(tetraPlanarMap, tetraOuterDart)`. -/
theorem tetra_respectsPlanarMapOrientation :
    RespectsPlanarMapOrientation tetraPlanarMap tetraOuterDart tetraCenter where
  rot_ccw d d' hfst hne hner := by
    have hd : 0 < 4 - 2 * Real.sqrt 3 := by
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hsub : ∀ a b : Fin 4,
        tetraCenter a - tetraCenter b =
          ((4 - 2 * Real.sqrt 3 : ℝ) : ℂ) * (tetraUnitDir a - tetraUnitDir b) := fun a b ↦ by
      simp [tetraCenter_apply, mul_sub]
    rw [hsub, hsub, hsub, ccwAngle_pos_smul hd hd, ccwAngle_pos_smul hd hd,
      tetraPlanarMap_rot_snd]
    have hv : d.snd ≠ d.fst := d.adj.ne.symm
    have hx : d'.snd ≠ d.fst := by rw [← hfst]; exact d'.adj.ne.symm
    have hxv : d'.snd ≠ d.snd := fun h ↦ hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
    have hxw : d'.snd ≠ tetraRotFun d.fst d.snd := fun h ↦ by
      apply hner
      apply SimpleGraph.Dart.ext
      exact Prod.ext (hfst.trans (tetraPlanarMap.rot_fst d).symm)
        (h.trans (tetraPlanarMap_rot_snd d).symm)
    exact ccwAngle_tetraUnitDir_sub_lt d.fst d.snd (tetraRotFun d.fst d.snd) d'.snd
      hv rfl hx hxv hxw
  outer_ccw d d' hd hd' hne hnef := by
    have hid := (tetraPlanarMap_sameFace_outer_iff d).mp hd
    have hid' := (tetraPlanarMap_sameFace_outer_iff d').mp hd'
    have hfst_d : d.fst ≠ 0 := (tetra_onOuter_iff d.fst).mp ⟨d, hd, rfl⟩
    have hfst_f : (tetraPlanarMap.facePerm d).fst ≠ 0 :=
      (tetra_onOuter_iff _).mp ⟨tetraPlanarMap.facePerm d, hd.trans ⟨1, by simp⟩, rfl⟩
    have hfst_d' : d'.fst ≠ 0 := (tetra_onOuter_iff d'.fst).mp ⟨d', hd', rfl⟩
    rw [unitDir_tetraCenter_of_ne_zero hfst_d, unitDir_tetraCenter_of_ne_zero hfst_f,
      unitDir_tetraCenter_of_ne_zero hfst_d', tetraPlanarMap.facePerm_fst]
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne_fst : d'.fst ≠ d.fst := fun h ↦
      hne (tetraPlanarMap.eq_of_sameFace_of_fst_eq isVertexConnected_two_completeGraph_fin4
        (hd'.symm.trans hd) h)
    have hne_snd : d'.fst ≠ d.snd := fun h ↦
      hnef (tetraPlanarMap.eq_of_sameFace_of_fst_eq isVertexConnected_two_completeGraph_fin4
        (hd'.symm.trans (hd.trans ⟨1, by simp⟩)) (h.trans (tetraPlanarMap.facePerm_fst d).symm))
    rcases d with ⟨⟨u, v⟩, huv⟩
    rcases d' with ⟨⟨u', v'⟩, huv'⟩
    change tetraFaceId u v = 0 at hid
    change tetraFaceId u' v' = 0 at hid'
    change u' ≠ u at hne_fst
    change u' ≠ v at hne_snd
    change ccwAngle (tetraUnitDir u) (tetraUnitDir v) <
      ccwAngle (tetraUnitDir u) (tetraUnitDir u')
    fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
      simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
        not_true_eq_false, tetraFaceId] at huv huv' hid hid' hne_fst hne_snd ⊢
    all_goals
      try contradiction
    all_goals
      apply ccwAngle_lt_of_cross
      · intro h0
        have hre := congrArg Complex.re h0
        simp only [tetraUnitDir_one, tetraUnitDir_two, tetraUnitDir_three,
          Complex.one_re, Complex.zero_re] at hre
        norm_num at hre
      · simp only [tetraUnitDir_one, tetraUnitDir_two, tetraUnitDir_three,
          Complex.one_re, Complex.one_im]; nlinarith
      · simp only [tetraUnitDir_one, tetraUnitDir_two, tetraUnitDir_three,
          Complex.one_re, Complex.one_im]; nlinarith

/-- Positive base-case witness: `(tetraCenter, tetraRadius)` is a full
`IsOrientedRootedTriangulationPacking` of `(tetraPlanarMap, tetraOuterDart, 0)`. -/
theorem tetra_isOrientedRootedTriangulationPacking :
    IsOrientedRootedTriangulationPacking tetraPlanarMap tetraOuterDart 0
      tetraCenter tetraRadius where
  toIsRootedTriangulationPacking := by
    rw [tetra_outerSet_eq]
    exact tetra_isRootedTriangulationPacking
  rot_ccw := tetra_respectsPlanarMapOrientation.rot_ccw
  outer_ccw := tetra_respectsPlanarMapOrientation.outer_ccw

end TetraPlanarMap

/-! ### 2. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **`2`-connectivity sharpness**: the complete graph $K_2$ on `Fin 2` is not
`2`-vertex-connected (matching `not_isTriangulationDiskPacking_twoVertex`, which shows its
`2`-vertex rooted disk packing is not a triangulation disk packing). -/
theorem not_isVertexConnected_two_completeGraph_fin2 :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_two_iff_card]
  rintro ⟨hcard, _⟩
  norm_num at hcard

/-- Complex-conjugate reflection of the tetrahedral packing centers `tetraCenter`. -/
@[expose] noncomputable def tetraConjCenter (v : Fin 4) : ℂ :=
  starRingEnd ℂ (tetraCenter v)

@[simp]
lemma tetraConjCenter_zero : tetraConjCenter 0 = 0 := by
  simp [tetraConjCenter]

private lemma tetraConjCenter_eq_swap (v : Fin 4) :
    tetraConjCenter v = tetraCenter (Equiv.swap (2 : Fin 4) 3 v) := by
  rw [tetraConjCenter, tetraCenter_apply, tetraCenter_apply, map_mul, Complex.conj_ofReal]
  congr 1
  fin_cases v <;> apply Complex.ext <;> simp [Equiv.swap_apply_def] <;> ring

/-- **Orientation sharpness (reflection preserves unoriented packing)**: the complex-conjugate
reflection `tetraConjCenter` of `tetraCenter` still satisfies the full unoriented
`IsRootedTriangulationPacking` predicate on `(K_4, {v | onOuter}, 0)`. -/
theorem tetraConj_isRootedTriangulationPacking :
    IsRootedTriangulationPacking (⊤ : SimpleGraph (Fin 4))
      {v : Fin 4 | SimpleGraph.onOuter tetraPlanarMap tetraOuterDart v} 0
      tetraConjCenter tetraRadius := by
  rw [tetra_outerSet_eq]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hσ_r : ∀ v : Fin 4, tetraRadius (σ v) = tetraRadius v := fun v ↦ by
    fin_cases v
    · rfl
    · rfl
    · exact (tetraRadius_of_ne_zero (by decide)).trans (tetraRadius_of_ne_zero (by decide)).symm
    · exact (tetraRadius_of_ne_zero (by decide)).trans (tetraRadius_of_ne_zero (by decide)).symm
  have hcomp_eq : packingIntersticeComplement tetraConjCenter tetraRadius =
      packingIntersticeComplement tetraCenter tetraRadius := by
    ext z
    simp only [mem_packingIntersticeComplement]
    constructor
    · refine fun ⟨hz, h⟩ ↦ ⟨hz, fun u ↦ ?_⟩
      have hu := h (σ u)
      have hss : σ (σ u) = u := Equiv.swap_apply_self 2 3 u
      rw [tetraConjCenter_eq_swap, hss, hσ_r] at hu
      exact hu
    · refine fun ⟨hz, h⟩ ↦ ⟨hz, fun u ↦ ?_⟩
      rw [tetraConjCenter_eq_swap, ← hσ_r u]
      exact h (σ u)
  refine
    { toRootedDiskCirclePacking :=
        { toCirclePacking := CirclePacking.of_add_r_le_dist tetraRadius_pos
            (fun u v hne ↦ by
              rw [tetraConjCenter_eq_swap, tetraConjCenter_eq_swap, ← hσ_r u, ← hσ_r v]
              exact tetra_rootedDiskCirclePacking.add_r_le_dist (σ.injective.ne hne))
            (fun u v hne ↦ by
              rw [tetraConjCenter_eq_swap, tetraConjCenter_eq_swap, ← hσ_r u, ← hσ_r v]
              have htop : ((⊤ : SimpleGraph (Fin 4)).Adj u v) ↔
                  ((⊤ : SimpleGraph (Fin 4)).Adj (σ u) (σ v)) := by
                simp [σ.injective.eq_iff]
              rw [htop]
              exact tetra_rootedDiskCirclePacking.adj_iff_tangent (σ.injective.ne hne))
          boundary_tangent := fun v hv ↦ by
            rw [tetraConjCenter_eq_swap, ← hσ_r v]
            exact tetra_rootedDiskCirclePacking.boundary_tangent (by
              fin_cases v <;> simp [Equiv.swap_apply_def] at hv ⊢)
          interior_in_disk := fun v hv ↦ by
            rw [tetraConjCenter_eq_swap, ← hσ_r v]
            exact tetra_rootedDiskCirclePacking.interior_in_disk (by
              fin_cases v <;> simp [Equiv.swap_apply_def] at hv ⊢)
          root_not_mem_boundary := by simp
          center_root := tetraConjCenter_zero }
      interstice_adj := fun _ _ _ _ hne _ _ ↦ hne
      interstice_boundary := fun z hz hcirc u hu ↦ by
        rw [hcomp_eq] at hz hcirc hu
        rw [tetraConjCenter_eq_swap, ← hσ_r u] at hu
        have hmem := tetra_isRootedTriangulationPacking.interstice_boundary z hz hcirc hu
        fin_cases u <;> simp [Equiv.swap_apply_def] at hmem ⊢
      interstice_halfPlane := fun z hz ↦ by
        rw [hcomp_eq] at hz
        obtain ⟨w, hw0, hw_cl, hw_c⟩ := tetra_isRootedTriangulationPacking.interstice_halfPlane z hz
        refine ⟨w, hw0, by simpa [hcomp_eq] using hw_cl, fun u hu hmeet ↦ ?_⟩
        rw [hcomp_eq, tetraConjCenter_eq_swap, ← hσ_r u] at hmeet
        rw [tetraConjCenter_eq_swap]
        have hσu : σ u ≠ 0 := by
          fin_cases u
          · exact absurd rfl hu
          all_goals decide
        exact hw_c (σ u) hσu hmeet }

/-- **Orientation sharpness (non-equivalence under rotations)**: no planar rotation
`rotateComplex θ` carries `tetraCenter` to its reflection `tetraConjCenter`. -/
theorem not_exists_rotate_tetraConj :
    ¬ ∃ θ : ℝ, ∀ v : Fin 4, tetraConjCenter v = rotateComplex θ (tetraCenter v) := by
  rintro ⟨θ, hθ⟩
  have h1 := hθ 1
  have h2 := hθ 2
  have hc1_ne : tetraCenter 1 ≠ 0 := tetra_rootedDiskCirclePacking.center_ne_zero_of_ne (by decide)
  have hconj1 : tetraConjCenter 1 = tetraCenter 1 := by
    rw [tetraConjCenter_eq_swap]
    have hs : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
    rw [hs]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [hconj1, rotateComplex_def] at h1
    exact mul_right_cancel₀ hc1_ne (by simpa using h1.symm)
  have h2' : tetraConjCenter 2 = tetraCenter 2 := by
    simpa [rotateComplex_def, hexp] using h2
  have him := congrArg Complex.im h2'
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [tetraConjCenter, tetraCenter_apply, tetraUnitDir_two, map_mul, Complex.conj_ofReal,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im]
    at him
  nlinarith

/-- **Orientation sharpness**: the reflected packing `tetraConjCenter` fails
`RespectsPlanarMapOrientation tetraPlanarMap tetraOuterDart`. -/
theorem not_respectsPlanarMapOrientation_tetraConj :
    ¬ RespectsPlanarMapOrientation tetraPlanarMap tetraOuterDart tetraConjCenter := by
  intro ho
  have hrot := ho.rot_ccw (d := ⟨(0, 1), by decide⟩) (d' := ⟨(0, 3), by decide⟩)
    rfl (by decide) (by
      intro h
      have hsnd := congrArg (fun d : (⊤ : SimpleGraph (Fin 4)).Dart ↦ d.snd) h
      rw [tetraPlanarMap_rot_snd] at hsnd
      exact absurd hsnd (by decide))
  rw [tetraPlanarMap_rot_snd] at hrot
  have hd : 0 < 4 - 2 * Real.sqrt 3 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hsub : ∀ v : Fin 4, tetraConjCenter v - tetraConjCenter 0 =
      ((4 - 2 * Real.sqrt 3 : ℝ) : ℂ) * tetraUnitDir (Equiv.swap (2 : Fin 4) 3 v) := fun v ↦ by
    rw [tetraConjCenter_eq_swap, tetraConjCenter_zero, sub_zero, tetraCenter_apply]
  have h2 : tetraRotFun 0 1 = 2 := rfl
  change ccwAngle (tetraConjCenter 1 - tetraConjCenter 0)
      (tetraConjCenter (tetraRotFun 0 1) - tetraConjCenter 0) <
    ccwAngle (tetraConjCenter 1 - tetraConjCenter 0)
      (tetraConjCenter 3 - tetraConjCenter 0) at hrot
  rw [h2, hsub 1, hsub 2, hsub 3, ccwAngle_pos_smul hd hd, ccwAngle_pos_smul hd hd] at hrot
  have hrev : ccwAngle (tetraUnitDir 1) (tetraUnitDir 2) <
      ccwAngle (tetraUnitDir 1) (tetraUnitDir 3) := by
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    apply ccwAngle_lt_of_cross
    · intro h0
      have hre := congrArg Complex.re h0
      simp only [tetraUnitDir_one, Complex.one_re, Complex.zero_re] at hre
      norm_num at hre
    · simp only [tetraUnitDir_one, tetraUnitDir_two, Complex.one_re, Complex.one_im]; linarith
    · simp only [tetraUnitDir_one, tetraUnitDir_three, Complex.one_re, Complex.one_im]; linarith
  have hswap1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have hswap2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have hswap3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  rw [hswap1, hswap2, hswap3] at hrot
  linarith

end SharpnessCounterexamples

/-! ### 3. Canonical Koebe--Andreev--Thurston Theorem and Rooted-Packing Interface -/

section KoebeAndreevThurston

/-- **Koebe--Andreev--Thurston Circle Packing Theorem for Finite Triangulations with Boundary in
$\mathbb{D}$**:

For every finite simple combinatorial triangulation with boundary `(M, d_out)`
(`IsTriangulationWithBoundary M d_out` on a finite vertex set `V`):
1. **Existence**: there exist centers `c : V → ℂ` and radii `r : V → ℝ` forming an oriented
   triangulation disk packing `IsOrientedTriangulationDiskPacking M d_out c r` in the open unit
   disk $\mathbb{D}$ with boundary circles `{v | SimpleGraph.onOuter M d_out v}` internally
   tangent to $\partial\mathbb{D}$.
2. **Möbius uniqueness**: any two oriented triangulation disk packings `(c₁, r₁)` and `(c₂, r₂)`
   of `(M, d_out)` differ by a disk Möbius automorphism `diskMobius θ w` (`‖w‖ < 1`), i.e.,
   `c₂ v = diskMobiusCenter θ w (c₁ v) (r₁ v)` and `r₂ v = diskMobiusRadius w (c₁ v) (r₁ v)`
   for every `v : V`.
3. **Rooted normalization and half-plane interstice property**: for every interior vertex `ρ : V`
   (`¬ SimpleGraph.onOuter M d_out ρ`), there exists an oriented rooted triangulation packing
   `IsOrientedRootedTriangulationPacking M d_out ρ c r`, and every oriented triangulation disk
   packing `(c, r)` of `(M, d_out)` with `c ρ = 0` satisfies
   `IsRootedTriangulationPacking G {v | SimpleGraph.onOuter M d_out v} ρ c r`.

Literature references:
- P. Koebe (1936), *Kontaktprobleme der konformen Abbildung*, *Berichte über die Verhandlungen der
  Sächsischen Akademie der Wissenschaften zu Leipzig, Mathematisch-Physische Klasse* **88**,
  141--164;
- E. M. Andreev (1970), *On convex polyhedra in Lobačevskiĭ spaces*, *Mathematics of the
  USSR-Sbornik* **10**, no. 3, 413--440 (DOI: `10.1070/SM1970v010n03ABEH001677`);
- W. P. Thurston (1978--1980), *The Geometry and Topology of Three-Manifolds*, Princeton
  University lecture notes, Chapter 13 (§13.6--13.7, Theorem 13.6.2; published in *Collected Works
  of William P. Thurston with Commentary*, Vol. IV, American Mathematical Society, 2022);
- B. Rodin and D. Sullivan (1987), *The convergence of circle packings to the Riemann mapping*,
  *Journal of Differential Geometry* **26**, no. 2, 349--360 (DOI: `10.4310/jdg/1214441375`);
- K. Stephenson (2005), *Introduction to Circle Packing: The Theory of Discrete Analytic
  Functions*, Cambridge University Press, Chapter 6, Theorem 6.3 (Maximal Packing Theorem) and
  Corollary 6.4 (ISBN `978-0-521-82356-2`, zbMATH `1074.52008`). -/
theorem koebe_andreev_thurston_disk_packing
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart)
    (hT : IsTriangulationWithBoundary M d_out) :
    (∃ (c : V → ℂ) (r : V → ℝ), IsOrientedTriangulationDiskPacking M d_out c r) ∧
    (∀ (c₁ : V → ℂ) (r₁ : V → ℝ) (c₂ : V → ℂ) (r₂ : V → ℝ),
      IsOrientedTriangulationDiskPacking M d_out c₁ r₁ →
      IsOrientedTriangulationDiskPacking M d_out c₂ r₂ →
      ∃ (θ : ℝ) (w : ℂ), ‖w‖ < 1 ∧
        ∀ v : V, c₂ v = diskMobiusCenter θ w (c₁ v) (r₁ v) ∧
          r₂ v = diskMobiusRadius w (c₁ v) (r₁ v)) ∧
    (∀ ρ : V, ¬ SimpleGraph.onOuter M d_out ρ →
      (∃ (c : V → ℂ) (r : V → ℝ), IsOrientedRootedTriangulationPacking M d_out ρ c r) ∧
      (∀ (c : V → ℂ) (r : V → ℝ),
        IsOrientedTriangulationDiskPacking M d_out c r → c ρ = 0 →
        IsRootedTriangulationPacking G {v | SimpleGraph.onOuter M d_out v} ρ c r)) := by
  obtain ⟨s, hs_range, hs_zero, hs_sum⟩ :=
    PaperLib.CirclePacking.exists_hyperbolicPackingRadii M d_out hT
  have hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0 := fun v hv ↦ (hs_zero v).mp hv
  obtain ⟨c₀, r₀, hdev₀⟩ :=
    PaperLib.CirclePacking.exists_isDevelopingPacking M d_out hT hs_range hs_sum
  refine ⟨⟨c₀, r₀,
    PaperLib.CirclePacking.isOrientedTriangulationDiskPacking_of_isDevelopingPacking
      hT hdev₀ hs_outer hs_sum⟩, ?_, ?_⟩
  · intro c₁ r₁ c₂ r₂ hp₁ hp₂
    obtain ⟨θ, w, hw, hc, hr⟩ :=
      PaperLib.CirclePacking.koebe_andreev_thurston_mobius_unique hT hp₁ hp₂
    exact ⟨θ, w, hw, fun v ↦ ⟨hc v, hr v⟩⟩
  · intro ρ hρ
    refine ⟨?_, ?_⟩
    · have hρ_lt1 : ‖c₀ ρ‖ + r₀ ρ < 1 :=
        PaperLib.CirclePacking.norm_add_r_lt_one_of_not_onOuter hdev₀ hs_sum hρ
      set w := -recenterParam (c₀ ρ) (r₀ ρ)
      have hw : ‖w‖ < 1 := by
        rw [norm_neg]; exact norm_recenterParam_lt_one (hdev₀.r_pos ρ) hρ_lt1
      have hdev' := hdev₀.diskMobius hT 0 hw
      have hc'ρ : diskMobiusCenter 0 w (c₀ ρ) (r₀ ρ) = 0 :=
        diskMobiusCenter_neg_recenterParam (hdev₀.r_pos ρ) hρ_lt1
      have hroot :=
        PaperLib.CirclePacking.isRootedTriangulationPacking_of_isDevelopingPacking
          hT hdev' hs_outer hs_sum hρ hc'ρ
      have horient :=
        (PaperLib.CirclePacking.respectsPlanarMapOrientation_of_isDevelopingPacking
          hT hdev' hs_outer hs_sum).1
      exact ⟨fun v ↦ diskMobiusCenter 0 w (c₀ v) (r₀ v),
        fun v ↦ diskMobiusRadius w (c₀ v) (r₀ v),
        { toIsRootedTriangulationPacking := hroot
          rot_ccw := horient.rot_ccw
          outer_ccw := horient.outer_ccw }⟩
    · intro c r hp hcρ
      obtain ⟨hdev, _, _, hs_out', _, hs_sum'⟩ :=
        PaperLib.CirclePacking.isOrientedTriangulationDiskPacking_to_isDevelopingPacking hT hp
      exact PaperLib.CirclePacking.isRootedTriangulationPacking_of_isDevelopingPacking
        hT hdev hs_out' hs_sum' hρ hcρ

/-- **Rotation uniqueness for oriented rooted triangulation packings**: any two oriented rooted
triangulation packings `(c₁, r₁)` and `(c₂, r₂)` of the same rooted finite triangulation with
boundary `(M, d_out, ρ)` have identical radii `r₂ = r₁` and differ by a planar rotation
`c₂ v = rotateComplex θ (c₁ v)`. -/
theorem eq_rotate_of_isOrientedRootedTriangulationPacking
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} {ρ : V}
    (hT : IsRootedTriangulationWithBoundary M d_out ρ)
    {c₁ c₂ : V → ℂ} {r₁ r₂ : V → ℝ}
    (h₁ : IsOrientedRootedTriangulationPacking M d_out ρ c₁ r₁)
    (h₂ : IsOrientedRootedTriangulationPacking M d_out ρ c₂ r₂) :
    ∃ θ : ℝ, ∀ v : V, c₂ v = rotateComplex θ (c₁ v) ∧ r₂ v = r₁ v := by
  have huniq := (koebe_andreev_thurston_disk_packing M d_out hT.toIsTriangulationWithBoundary).2.1
  obtain ⟨θ, w, hw, hvw⟩ := huniq c₁ r₁ c₂ r₂
    h₁.toIsOrientedTriangulationDiskPacking h₂.toIsOrientedTriangulationDiskPacking
  have hroot := (hvw ρ).1
  rw [h₁.center_root, h₂.center_root] at hroot
  have hw0 : w = 0 := eq_zero_of_diskMobiusCenter_zero_eq_zero hw (h₁.r_pos ρ).le
    h₁.r_root_lt_one hroot.symm
  subst hw0
  refine ⟨θ, fun v ↦ ?_⟩
  simpa using hvw v

/-- Existence and uniqueness up to rotation of an oriented rooted triangulation packing in
$\mathbb{D}$ for every finite rooted triangulation with boundary `(M, d_out, ρ)`. -/
theorem exists_orientedRootedTriangulationPacking
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V)
    (hT : IsRootedTriangulationWithBoundary M d_out ρ) :
    ∃ (c : V → ℂ) (r : V → ℝ),
      IsOrientedRootedTriangulationPacking M d_out ρ c r ∧
      ∀ (c' : V → ℂ) (r' : V → ℝ),
        IsOrientedRootedTriangulationPacking M d_out ρ c' r' →
        ∃ θ : ℝ, ∀ v : V, c' v = rotateComplex θ (c v) ∧ r' v = r v := by
  obtain ⟨c, r, hpack⟩ :=
    ((koebe_andreev_thurston_disk_packing M d_out hT.toIsTriangulationWithBoundary).2.2
      ρ hT.root_not_onOuter).1
  exact ⟨c, r, hpack, fun c' r' hpack' ↦
    eq_rotate_of_isOrientedRootedTriangulationPacking hT hpack hpack'⟩

/-- Canonical choice of circle centers in $\mathbb{D}$ for a finite rooted triangulation with
boundary `(M, d_out, ρ)`, unique up to a global planar rotation `rotateComplex θ`. -/
noncomputable def canonicalRootedPackingCenter
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V)
    (hT : IsRootedTriangulationWithBoundary M d_out ρ) : V → ℂ :=
  Classical.choose (exists_orientedRootedTriangulationPacking M d_out ρ hT)

/-- Canonical Euclidean circle radius $\mathrm{rad}_\rho(v)$ in the unit-disk circle packing of a
finite rooted triangulation with boundary `(M, d_out, ρ)`. By rotation uniqueness, this radius is
strictly independent of the choice of oriented rooted packing. -/
noncomputable def canonicalRootedPackingRadius
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V)
    (hT : IsRootedTriangulationWithBoundary M d_out ρ) : V → ℝ :=
  Classical.choose
    (Classical.choose_spec (exists_orientedRootedTriangulationPacking M d_out ρ hT))

/-- The canonical centers and radii satisfy `IsOrientedRootedTriangulationPacking`. -/
theorem canonicalRootedPacking_isOrientedRootedTriangulationPacking
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V)
    (hT : IsRootedTriangulationWithBoundary M d_out ρ) :
    IsOrientedRootedTriangulationPacking M d_out ρ
      (canonicalRootedPackingCenter M d_out ρ hT)
      (canonicalRootedPackingRadius M d_out ρ hT) :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_orientedRootedTriangulationPacking M d_out ρ hT))).1

/-- The canonical centers and radii satisfy `IsRootedTriangulationPacking`. -/
theorem canonicalRootedPacking_isRootedTriangulationPacking
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (ρ : V)
    (hT : IsRootedTriangulationWithBoundary M d_out ρ) :
    IsRootedTriangulationPacking G {v | SimpleGraph.onOuter M d_out v} ρ
      (canonicalRootedPackingCenter M d_out ρ hT)
      (canonicalRootedPackingRadius M d_out ρ hT) :=
  (canonicalRootedPacking_isOrientedRootedTriangulationPacking
    M d_out ρ hT).toIsRootedTriangulationPacking

/-- **Well-definedness of `rad_ρ(v)`**: every oriented rooted triangulation packing `(c, r)` of
`(M, d_out, ρ)` has the same radius function as `canonicalRootedPackingRadius M d_out ρ hT`. -/
theorem canonicalRootedPackingRadius_eq_of_packing
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} {ρ : V}
    (hT : IsRootedTriangulationWithBoundary M d_out ρ)
    {c : V → ℂ} {r : V → ℝ}
    (hpack : IsOrientedRootedTriangulationPacking M d_out ρ c r) (v : V) :
    r v = canonicalRootedPackingRadius M d_out ρ hT v := by
  obtain ⟨_, hθ⟩ := eq_rotate_of_isOrientedRootedTriangulationPacking hT
    (canonicalRootedPacking_isOrientedRootedTriangulationPacking M d_out ρ hT) hpack
  exact (hθ v).2

/-- **Uniqueness up to rotation of canonical centers**: every oriented rooted triangulation packing
`(c, r)` of `(M, d_out, ρ)` has centers differing from `canonicalRootedPackingCenter M d_out ρ hT`
by a single planar rotation `rotateComplex θ`. -/
theorem canonicalRootedPackingCenter_eq_rotate_of_packing
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} {ρ : V}
    (hT : IsRootedTriangulationWithBoundary M d_out ρ)
    {c : V → ℂ} {r : V → ℝ}
    (hpack : IsOrientedRootedTriangulationPacking M d_out ρ c r) :
    ∃ θ : ℝ, ∀ v : V, c v = rotateComplex θ (canonicalRootedPackingCenter M d_out ρ hT v) := by
  obtain ⟨θ, hθ⟩ := eq_rotate_of_isOrientedRootedTriangulationPacking hT
    (canonicalRootedPacking_isOrientedRootedTriangulationPacking M d_out ρ hT) hpack
  exact ⟨θ, fun v ↦ (hθ v).1⟩

/-- Concrete evaluation of the canonical rooted packing radii on the tetrahedral triangulation
$K_4$: `canonicalRootedPackingRadius` agrees identically with `tetraRadius`. -/
theorem canonicalRootedPackingRadius_tetra (v : Fin 4) :
    canonicalRootedPackingRadius tetraPlanarMap tetraOuterDart 0
      tetra_isRootedTriangulationWithBoundary v = tetraRadius v :=
  (canonicalRootedPackingRadius_eq_of_packing tetra_isRootedTriangulationWithBoundary
    tetra_isOrientedRootedTriangulationPacking v).symm

end KoebeAndreevThurston

end PlanarPacking
