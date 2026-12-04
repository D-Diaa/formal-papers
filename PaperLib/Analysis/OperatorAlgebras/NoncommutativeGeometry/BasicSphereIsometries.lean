module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumIsometryGroup

/-!
# Quantum Isometry Groups of the Four Basic Spheres

This module identifies the universal affine quantum isometry Woronowicz algebras `C(G^+(S))` of the
four basic spheres `S^{N-1}_{ℂ,+}`, `S^{N-1}_{ℝ,+}`, `S^{N-1}_ℂ`, and `S^{N-1}_ℝ` with `C(U_N^+)`,
`C(O_N^+)`, `C(U_N)`, and `C(O_N)`:

1. **Commutative and real-commutative sphere presentations**: defines `commSphereRels N` and
   `realCommSphereRels N`, proves the general norm-dense `*`-subalgebra commutativity criterion
   `mul_comm_of_dense_adjoin_comm`, and registers `CommCStarAlgebra` instances on
   `SubmanifoldAlgebra N (commSphereRels N)` and `SubmanifoldAlgebra N (realCommSphereRels N)`.
2. **Self-adjointness and Bhowmick–Goswami commutativity**: proves that any Woronowicz algebra
   acting affinely on `FreeRealSphereAlgebra N` has self-adjoint generators
   (`star_u_eq_of_affineSphereAction_real`), and that any Woronowicz algebra acting affinely on the
   classical complex or real sphere is commutative (`mul_comm_of_affineSphereAction_commSphere`,
   `mul_comm_of_affineSphereAction_realCommSphere`) via two-point coordinate characters and the
   Bhowmick–Goswami antipode-involution trick.
3. **Quantum isometry equivalences**: constructs the four coordinate-preserving unital
   `*`-isomorphisms `affineIsometryEquivFreeUnitary`, `affineIsometryEquivFreeOrthogonal`,
   `affineIsometryEquivClassicalUnitary`, and `affineIsometryEquivClassicalOrthogonal`.

## Main declarations

- `CStarAlgebra.commSphereRels`, `CStarAlgebra.realCommSphereRels`,
  `CStarAlgebra.mul_comm_of_dense_adjoin_comm`: commutative and real-commutative sphere relations
  and density-based commutativity criterion.
- `CStarAlgebra.star_u_eq_of_affineSphereAction_real`,
  `CStarAlgebra.mul_comm_of_affineSphereAction_commSphere`,
  `CStarAlgebra.mul_comm_of_affineSphereAction_realCommSphere`: self-adjointness and
  Bhowmick–Goswami commutativity of quantum isometry algebras.
- `CStarAlgebra.affineIsometryEquivFreeUnitary`,
  `CStarAlgebra.affineIsometryEquivFreeOrthogonal`,
  `CStarAlgebra.affineIsometryEquivClassicalUnitary`,
  `CStarAlgebra.affineIsometryEquivClassicalOrthogonal`: coordinate-preserving `*`-isomorphisms
  identifying `C(G^+(S))` with `C(U_N^+)`, `C(O_N^+)`, `C(U_N)`, and `C(O_N)`.
-/

@[expose] public section

open Finset Function Set Topology TauCeti
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Pointwise TensorProduct

namespace CStarAlgebra

/-- Commutativity `*`-polynomial relations cutting out `S^{N-1}_ℂ` inside `S^{N-1}_{ℂ,+}`. -/
noncomputable def commSphereRels (N : ℕ) : Set (StarPolynomial ℂ (Fin N)) :=
  {p | ∃ i k : Fin N,
      p = StarPolynomial.X i * StarPolynomial.X k - StarPolynomial.X k * StarPolynomial.X i} ∪
    {p | ∃ i k : Fin N,
      p = StarPolynomial.X i * star (StarPolynomial.X k) -
        star (StarPolynomial.X k) * StarPolynomial.X i}

/-- Self-adjointness and commutativity `*`-polynomial relations cutting out `S^{N-1}_ℝ` inside
`S^{N-1}_{ℂ,+}`. -/
noncomputable def realCommSphereRels (N : ℕ) : Set (StarPolynomial ℂ (Fin N)) :=
  selfAdjointRels N ∪ commSphereRels N

/-- General C*-algebra commutativity criterion: if `T ⊆ A` generates a norm-dense `*`-subalgebra
and elements of `T` commute with elements of `T` and `star '' T`, then `A` is commutative. -/
theorem mul_comm_of_dense_adjoin_comm {A : Type*} [CStarAlgebra A] {T : Set A}
    (hdense : (StarAlgebra.adjoin ℂ T).topologicalClosure = ⊤)
    (hTT : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x)
    (hTstar : ∀ x ∈ T, ∀ y ∈ T, x * star y = star y * x) (a b : A) :
    a * b = b * a := by
  let U : Set A := T ∪ star T
  have hUU : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := by
    rintro x (hx | hx) y (hy | hy)
    · exact hTT x hx y hy
    · simpa using hTstar x hx (star y) hy
    · simpa using (hTstar y hy (star x) hx).symm
    · simpa [← star_mul] using congrArg star (hTT (star y) hy (star x) hx)
  let S₀ := StarAlgebra.adjoin ℂ T
  have hS₀ : ∀ x ∈ S₀, ∀ y ∈ S₀, x * y = y * x := fun x hx y hy ↦ by
    have hx' : x ∈ Algebra.adjoin ℂ U := hx
    have hy' : y ∈ Algebra.adjoin ℂ U := hy
    refine Algebra.adjoin_induction (p := fun x _ ↦ x * y = y * x) ?_ ?_ ?_ ?_ hx'
    · intro x₀ hx₀
      refine Algebra.adjoin_induction (p := fun y _ ↦ x₀ * y = y * x₀) ?_ ?_ ?_ ?_ hy'
      · intro y₀ hy₀; exact hUU x₀ hx₀ y₀ hy₀
      · intro c; rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
          one_mul]
      · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
      · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
    · intro c; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · intro u v _ _ hu hv; rw [add_mul, mul_add, hu, hv]
    · intro u v _ _ hu hv; rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
  have hleft : ∀ x ∈ S₀, x * b = b * x := fun x hx ↦
    (isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)).closure_subset_iff.mpr (fun y hy ↦ hS₀ x hx y hy)
      (by rw [← StarSubalgebra.topologicalClosure_coe, hdense]; trivial)
  exact (isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)).closure_subset_iff.mpr hleft
    (by rw [← StarSubalgebra.topologicalClosure_coe, hdense]; trivial)

/-- `SubmanifoldAlgebra N (commSphereRels N)` is commutative. -/
noncomputable instance instCommCStarAlgebraCommSphere (N : ℕ) :
    CommCStarAlgebra (SubmanifoldAlgebra N (commSphereRels N)) where
  mul_comm := mul_comm_of_dense_adjoin_comm
    (SubmanifoldAlgebra.topologicalClosure_coordAlgebra N (commSphereRels N))
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
      simpa [sub_eq_zero] using SubmanifoldAlgebra.lift_coord_eq_zero_of_mem
        (N := N) (R := commSphereRels N) (Or.inl ⟨i, k, rfl⟩))
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
      simpa [sub_eq_zero] using SubmanifoldAlgebra.lift_coord_eq_zero_of_mem
        (N := N) (R := commSphereRels N) (Or.inr ⟨i, k, rfl⟩))

/-- `SubmanifoldAlgebra N (realCommSphereRels N)` is commutative. -/
noncomputable instance instCommCStarAlgebraRealCommSphere (N : ℕ) :
    CommCStarAlgebra (SubmanifoldAlgebra N (realCommSphereRels N)) where
  mul_comm := mul_comm_of_dense_adjoin_comm
    (SubmanifoldAlgebra.topologicalClosure_coordAlgebra N (realCommSphereRels N))
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
      simpa [sub_eq_zero] using SubmanifoldAlgebra.lift_coord_eq_zero_of_mem
        (N := N) (R := realCommSphereRels N) (Or.inr (Or.inl ⟨i, k, rfl⟩)))
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
      simpa [sub_eq_zero] using SubmanifoldAlgebra.lift_coord_eq_zero_of_mem
        (N := N) (R := realCommSphereRels N) (Or.inr (Or.inr ⟨i, k, rfl⟩)))

/-- **Quantum Isometry Group of `S^{N-1}_{ℂ,+}`**: `C(G^+(S^{N-1}_{ℂ,+})) ≃⋆ₐ[ℂ] C(U_N^+)`. -/
noncomputable def affineIsometryEquivFreeUnitary (N : ℕ) :
    (AffineQuantumIsometryWoronowicz N ∅).A ≃⋆ₐ[ℂ] FreeUnitaryAlgebra N :=
  let fwd : (AffineQuantumIsometryWoronowicz N ∅).A →⋆ₐ[ℂ] FreeUnitaryAlgebra N :=
    affineIsometryLift (W := FreeUnitaryWoronowicz N) (.id ℂ _) (fun _ _ ↦ rfl)
      (by intro _ hf; exact False.elim hf)
  let bwd := mkAffineIsometry N ∅
  StarAlgEquiv.ofStarAlgHom fwd bwd
    ((AffineQuantumIsometryWoronowicz N ∅).hom_ext fun i j ↦
      congrArg bwd (affineIsometryLift_u (W := FreeUnitaryWoronowicz N) (.id ℂ _)
        (fun _ _ ↦ rfl) (by intro _ hf; exact False.elim hf) i j))
    (FreeUnitaryAlgebra.hom_ext fun i j ↦ affineIsometryLift_u _ _ _ i j)

lemma star_u_eq_of_selfAdjoint_subset {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hR : selfAdjointRels N ⊆ R)
    (hej : ∀ (j : Fin N), ∀ f ∈ R,
      StarPolynomial.lift (fun m : Fin N ↦ if m = j then (1 : ℂ) else 0) f = 0)
    (hact : IsAffineSphereAction R W.u) (j i : Fin N) : star (W.u j i) = W.u j i := by
  let ej : Fin N → ℂ := fun m ↦ if m = j then 1 else 0
  have hej1 : ∑ m : Fin N, star (ej m) * ej m = 1 := by
    rw [Fintype.sum_eq_single j]; · simp [ej]
    · intro m hm; simp [ej, hm]
  let χ := SubmanifoldAlgebra.lift ej hej1 (by simpa [mul_comm] using hej1) (hej j)
  have hzero := congrArg (SpatialTensorProduct.sliceLeftCharHom χ) (hact _ (hR ⟨i, rfl⟩))
  simp only [map_zero, map_sub, map_star, StarPolynomial.lift_X, affineSphereTarget_def, map_sum,
    SpatialTensorProduct.sliceLeftCharHom_tmul] at hzero
  have hsum : (∑ m : Fin N, χ (SubmanifoldAlgebra.coord N R m) • W.u m i) = W.u j i := by
    rw [Fintype.sum_eq_single j]; · simp [χ, ej]
    · intro m hm; simp [χ, ej, hm]
  rw [hsum] at hzero; exact (sub_eq_zero.mp hzero).symm

/-- If a Woronowicz algebra `W` acts affinely on `FreeRealSphereAlgebra N` (`selfAdjointRels N`),
all fundamental coordinates `W.u j i` are self-adjoint (`W.u = ū`). -/
theorem star_u_eq_of_affineSphereAction_real {N : ℕ} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction (selfAdjointRels N) W.u) (j i : Fin N) :
    star (W.u j i) = W.u j i :=
  star_u_eq_of_selfAdjoint_subset Subset.rfl
    (by rintro p _ ⟨m, rfl⟩; simp only [map_sub, map_star, StarPolynomial.lift_X]; split_ifs <;>
      simp) hact j i

private lemma sum_two_points {M : Type*} [AddCommMonoid M] {N : ℕ} {j l : Fin N} (hjl : j ≠ l)
    (f : Fin N → M) (hf : ∀ m : Fin N, m ≠ j → m ≠ l → f m = 0) :
    ∑ m : Fin N, f m = f j + f l := by
  rw [← Finset.add_sum_erase _ _ (mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjl, mem_univ l⟩),
    Finset.sum_eq_zero fun m hm ↦ hf m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      (Finset.mem_erase.mp hm).1, add_zero]

lemma isOrthogonalCoordMatrix_of_star_eq {N : ℕ} (W : WoronowiczAlgebra.{0} N)
    (hsa : ∀ i j : Fin N, star (W.u i j) = W.u i j) : IsOrthogonalCoordMatrix W.u := by
  obtain ⟨hbi₁, hbi₂, _, _⟩ := isBiunitaryMatrix_iff.mp W.isBiunitaryMatrix_u
  refine ⟨hsa, Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact (Finset.sum_congr rfl fun k _ ↦ by conv_lhs => rw [← hsa k i]).trans (hbi₁ i j)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact (Finset.sum_congr rfl fun k _ ↦ by conv_lhs => rw [← hsa j k]).trans (hbi₂ i j)

lemma isAffineSphereAction_freeOrthogonal (N : ℕ) :
    IsAffineSphereAction (selfAdjointRels N) (FreeOrthogonalWoronowicz N).u := by
  rintro _ ⟨i, rfl⟩
  rw [map_sub, map_star, StarPolynomial.lift_X, affineSphereTarget_def, star_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SpatialTensorProduct.star_tmul]
  change SpatialTensorProduct.tmul _ _ (FreeRealSphereAlgebra.gen N j)
      (FreeOrthogonalAlgebra.u N j i) =
    SpatialTensorProduct.tmul _ _ (star (FreeRealSphereAlgebra.gen N j))
      (star (FreeOrthogonalAlgebra.u N j i))
  rw [FreeRealSphereAlgebra.star_gen N j, FreeOrthogonalAlgebra.star_u N j i]

/-- **Quantum Isometry Group of `S^{N-1}_{ℝ,+}`**: `C(G^+(S^{N-1}_{ℝ,+})) ≃⋆ₐ[ℂ] C(O_N^+)`. -/
noncomputable def affineIsometryEquivFreeOrthogonal (N : ℕ) :
    (AffineQuantumIsometryWoronowicz N (selfAdjointRels N)).A ≃⋆ₐ[ℂ] FreeOrthogonalAlgebra N :=
  let horth : IsOrthogonalCoordMatrix (AffineQuantumIsometryWoronowicz N (selfAdjointRels N)).u :=
    isOrthogonalCoordMatrix_of_star_eq _
      (star_u_eq_of_affineSphereAction_real
        (isAffineSphereAction_mkQuotient_affineIsometryIdeal N (selfAdjointRels N)))
  let fwd : (AffineQuantumIsometryWoronowicz N (selfAdjointRels N)).A →⋆ₐ[ℂ]
      FreeOrthogonalAlgebra N :=
    affineIsometryLift (W := FreeOrthogonalWoronowicz N)
      (FreeOrthogonalAlgebra.ofFreeUnitary N) (fun _ _ ↦ rfl)
      (isAffineSphereAction_freeOrthogonal N)
  let bwd : FreeOrthogonalAlgebra N →⋆ₐ[ℂ]
      (AffineQuantumIsometryWoronowicz N (selfAdjointRels N)).A :=
    FreeOrthogonalAlgebra.lift _ horth
  StarAlgEquiv.ofStarAlgHom fwd bwd
    ((AffineQuantumIsometryWoronowicz N (selfAdjointRels N)).hom_ext fun i j ↦
      (congrArg bwd (affineIsometryLift_u (W := FreeOrthogonalWoronowicz N)
        (FreeOrthogonalAlgebra.ofFreeUnitary N) (fun _ _ ↦ rfl)
        (isAffineSphereAction_freeOrthogonal N) i j)).trans
        (FreeOrthogonalAlgebra.lift_u _ horth i j))
    (FreeOrthogonalAlgebra.hom_ext fun i j ↦
      (congrArg fwd (FreeOrthogonalAlgebra.lift_u _ horth i j)).trans
        (affineIsometryLift_u (W := FreeOrthogonalWoronowicz N)
          (FreeOrthogonalAlgebra.ofFreeUnitary N) (fun _ _ ↦ rfl)
          (isAffineSphereAction_freeOrthogonal N) i j))

private lemma u_comm_of_real_sphere_comm {N : ℕ} (W : WoronowiczAlgebra.{0} N)
    (hreal : ∀ x : Fin N → ℝ, ∑ m : Fin N, (x m) ^ 2 = 1 →
      ∀ i k : Fin N,
        (∑ m : Fin N, ((x m : ℝ) : ℂ) • W.u m i) *
          (∑ m : Fin N, ((x m : ℝ) : ℂ) • W.u m k) =
        (∑ m : Fin N, ((x m : ℝ) : ℂ) • W.u m k) *
          (∑ m : Fin N, ((x m : ℝ) : ℂ) • W.u m i))
    (j l i k : Fin N) : W.u j i * W.u l k = W.u l k * W.u j i := by
  have hsame (p r t : Fin N) : W.u p r * W.u p t = W.u p t * W.u p r := by
    let ep : Fin N → ℝ := fun m ↦ if m = p then 1 else 0
    have hep : ∑ m : Fin N, (ep m) ^ 2 = 1 := by
      rw [Fintype.sum_eq_single p]; · simp [ep]
      · intro m hm; simp [ep, hm]
    have hsum (w : Fin N) : (∑ m : Fin N, ((ep m : ℝ) : ℂ) • W.u m w) = W.u p w := by
      rw [Fintype.sum_eq_single p]; · simp [ep]
      · intro m hm; simp [ep, hm]
    have hp := hreal ep hep r t; rwa [hsum r, hsum t] at hp
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs_sq : s * s = 2⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  have hsc_ne : ((s : ℂ) * (s : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  have hsym (p q r t : Fin N) :
      (W.u p r * W.u q t - W.u q t * W.u p r) +
        (W.u q r * W.u p t - W.u p t * W.u q r) = 0 := by
    by_cases hpq : p = q
    · subst hpq; simp [hsame p r t]
    · let xp : Fin N → ℝ := fun m ↦ if m = p then s else if m = q then s else 0
      have hxp : ∑ m : Fin N, (xp m) ^ 2 = 1 := by
        rw [sum_two_points hpq _ fun m hmp hmq ↦ by simp [xp, hmp, hmq]]
        simp only [xp, ↓reduceIte, Ne.symm hpq, sq, hs_sq]; norm_num
      have hsum (w : Fin N) :
          (∑ m : Fin N, ((xp m : ℝ) : ℂ) • W.u m w) = (s : ℂ) • (W.u p w + W.u q w) := by
        rw [sum_two_points hpq _ fun m hmp hmq ↦ by simp [xp, hmp, hmq]]
        simp [xp, Ne.symm hpq, smul_add]
      have hp := hreal xp hxp r t
      rw [hsum r, hsum t, smul_mul_smul_comm, smul_mul_smul_comm] at hp
      have heq : (W.u p r + W.u q r) * (W.u p t + W.u q t) =
          (W.u p t + W.u q t) * (W.u p r + W.u q r) :=
        (inv_smul_smul₀ hsc_ne _).symm.trans
          ((congrArg (((s : ℂ) * (s : ℂ))⁻¹ • ·) hp).trans (inv_smul_smul₀ hsc_ne _))
      have hsub := sub_eq_zero.mpr heq
      simp only [add_mul, mul_add, hsame p r t, hsame q r t] at hsub
      abel_nf at hsub ⊢; exact hsub
  have h1 := hsym j l i k
  have h2_raw := congrArg (fun x ↦ star (W.antipodeLin x)) (hsym i k j l)
  have htrans (p q r t : Fin N) :
      star (W.antipodeLin (W.u p q * W.u r t)) = W.u q p * W.u t r := by
    rw [W.antipodeLin_mul, W.antipodeLin_u, W.antipodeLin_u, star_mul, star_star, star_star]
  simp only [map_add, map_sub, map_zero, star_add, star_sub, star_zero, htrans] at h2_raw
  let d₁ := W.u j i * W.u l k - W.u l k * W.u j i
  let d₂ := W.u l i * W.u j k - W.u j k * W.u l i
  have hdiff_d : d₁ - d₂ = 0 := by
    change (W.u j i * W.u l k - W.u l k * W.u j i) -
      (W.u l i * W.u j k - W.u j k * W.u l i) = 0
    abel_nf at h2_raw ⊢; exact h2_raw
  have h2d₁ : (2 : ℂ) • d₁ = 0 := by
    calc (2 : ℂ) • d₁ = (d₁ + d₂) + (d₁ - d₂) := by rw [two_smul ℂ d₁]; abel
      _ = 0 := by rw [h1, hdiff_d, add_zero]
  exact sub_eq_zero.mp
    ((inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) d₁).symm.trans (by rw [h2d₁, smul_zero]))

/-- **Bhowmick–Goswami Commutativity Theorem**: if a Woronowicz algebra `W` acts affinely on the
classical complex sphere `SubmanifoldAlgebra N (commSphereRels N)`, then `W.A` is commutative. -/
theorem mul_comm_of_affineSphereAction_commSphere {N : ℕ} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction (commSphereRels N) W.u) (a b : W.A) : a * b = b * a := by
  let Φ := liftSphereCoaction W.isBiunitaryMatrix_u hact
  have hpoint_comm : ∀ (z : Fin N → ℂ), ∑ m : Fin N, star (z m) * z m = 1 →
      ∀ i k : Fin N,
        (∑ m : Fin N, z m • W.u m i) * (∑ m : Fin N, z m • W.u m k) =
          (∑ m : Fin N, z m • W.u m k) * (∑ m : Fin N, z m • W.u m i) ∧
        (∑ m : Fin N, z m • W.u m i) * star (∑ m : Fin N, z m • W.u m k) =
          star (∑ m : Fin N, z m • W.u m k) * (∑ m : Fin N, z m • W.u m i) := by
    intro z hz i k
    have hz_rel : ∀ f ∈ commSphereRels N, StarPolynomial.lift z f = 0 := by
      rintro _ (⟨p, q, rfl⟩ | ⟨p, q, rfl⟩) <;> simp [mul_comm]
    let χ := SubmanifoldAlgebra.lift z hz (by simpa [mul_comm] using hz) hz_rel
    let ψ := (SpatialTensorProduct.sliceLeftCharHom χ).comp Φ
    have hψ (m : Fin N) :
        ψ (SubmanifoldAlgebra.coord N (commSphereRels N) m) = ∑ r : Fin N, z r • W.u r m := by
      simp [ψ, Φ, affineSphereTarget_def, χ]
    have hc1 := congrArg ψ (mul_comm (SubmanifoldAlgebra.coord N (commSphereRels N) i)
      (SubmanifoldAlgebra.coord N (commSphereRels N) k))
    have hc2 := congrArg ψ (mul_comm (SubmanifoldAlgebra.coord N (commSphereRels N) i)
      (star (SubmanifoldAlgebra.coord N (commSphereRels N) k)))
    simp only [map_mul, map_star, hψ] at hc1 hc2; exact ⟨hc1, hc2⟩
  have hsame_row (j i k : Fin N) : W.u j i * star (W.u j k) = star (W.u j k) * W.u j i := by
    let z : Fin N → ℂ := fun m ↦ if m = j then 1 else 0
    have hz : ∑ m : Fin N, star (z m) * z m = 1 := by
      rw [Fintype.sum_eq_single j]; · simp [z]
      · intro m hm; simp [z, hm]
    have hsum (p : Fin N) : (∑ m : Fin N, z m • W.u m p) = W.u j p := by
      rw [Fintype.sum_eq_single j]; · simp [z]
      · intro m hm; simp [z, hm]
    have hp := (hpoint_comm z hz i k).2; rwa [hsum i, hsum k] at hp
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs_sq : s * s = 2⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  let sc : ℂ := s
  have hsc_sq_ne : sc * sc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  have hsc_star : star sc = sc := Complex.conj_ofReal s
  have hsc_norm : star sc * sc + star sc * sc = 1 := by
    rw [hsc_star]; change ((s : ℂ) * (s : ℂ)) + ((s : ℂ) * (s : ℂ)) = 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hs_sq]; norm_num
  have hpair_star (j l i k : Fin N) : W.u j i * star (W.u l k) = star (W.u l k) * W.u j i := by
    by_cases hjl : j = l
    · subst hjl; exact hsame_row j i k
    · let z₁ : Fin N → ℂ := fun m ↦ if m = j then sc else if m = l then sc else 0
      have hz₁ : ∑ m : Fin N, star (z₁ m) * z₁ m = 1 := by
        rw [sum_two_points hjl _ fun m hmj hml ↦ by simp [z₁, hmj, hml]]
        simp only [z₁, ↓reduceIte, Ne.symm hjl]; exact hsc_norm
      have hsum₁ (p : Fin N) : (∑ m : Fin N, z₁ m • W.u m p) = sc • (W.u j p + W.u l p) := by
        rw [sum_two_points hjl _ fun m hmj hml ↦ by simp [z₁, hmj, hml]]
        simp [z₁, Ne.symm hjl, smul_add]
      have hp₁ := (hpoint_comm z₁ hz₁ i k).2
      rw [hsum₁ i, hsum₁ k, star_smul, hsc_star, star_add, smul_mul_smul_comm,
        smul_mul_smul_comm] at hp₁
      have heq₁ : (W.u j i + W.u l i) * (star (W.u j k) + star (W.u l k)) =
          (star (W.u j k) + star (W.u l k)) * (W.u j i + W.u l i) :=
        (inv_smul_smul₀ hsc_sq_ne _).symm.trans ((congrArg ((sc * sc)⁻¹ • ·) hp₁).trans
          (inv_smul_smul₀ hsc_sq_ne _))
      let z₂ : Fin N → ℂ := fun m ↦ if m = j then sc else if m = l then sc * Complex.I else 0
      have hz₂ : ∑ m : Fin N, star (z₂ m) * z₂ m = 1 := by
        rw [sum_two_points hjl _ fun m hmj hml ↦ by simp [z₂, hmj, hml]]
        have hI : star (sc * Complex.I) * (sc * Complex.I) = star sc * sc := by
          rw [star_mul, Complex.star_def, Complex.conj_I]
          change (-Complex.I * star sc) * (sc * Complex.I) = star sc * sc
          calc (-Complex.I * star sc) * (sc * Complex.I)
              = -(Complex.I * Complex.I) * (star sc * sc) := by ring
            _ = star sc * sc := by rw [Complex.I_mul_I]; ring
        simp only [z₂, ↓reduceIte, Ne.symm hjl, hI]; exact hsc_norm
      have hsum₂ (p : Fin N) :
          (∑ m : Fin N, z₂ m • W.u m p) = sc • (W.u j p + Complex.I • W.u l p) := by
        rw [sum_two_points hjl _ fun m hmj hml ↦ by simp [z₂, hmj, hml]]
        simp [z₂, Ne.symm hjl, smul_add, smul_smul]
      have hp₂ := (hpoint_comm z₂ hz₂ i k).2
      have hstar_I : star (Complex.I : ℂ) = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
      rw [hsum₂ i, hsum₂ k, star_smul, hsc_star, star_add, star_smul, hstar_I,
        smul_mul_smul_comm, smul_mul_smul_comm] at hp₂
      have heq₂ : (W.u j i + Complex.I • W.u l i) *
            (star (W.u j k) + (-Complex.I) • star (W.u l k)) =
          (star (W.u j k) + (-Complex.I) • star (W.u l k)) *
            (W.u j i + Complex.I • W.u l i) :=
        (inv_smul_smul₀ hsc_sq_ne _).symm.trans ((congrArg ((sc * sc)⁻¹ • ·) hp₂).trans
          (inv_smul_smul₀ hsc_sq_ne _))
      let c₁ := W.u j i * star (W.u l k) - star (W.u l k) * W.u j i
      let c₂ := W.u l i * star (W.u j k) - star (W.u j k) * W.u l i
      have hrel₁ : c₁ + c₂ = 0 := by
        have hsub := sub_eq_zero.mpr heq₁
        simp only [add_mul, mul_add, hsame_row j i k, hsame_row l i k] at hsub
        dsimp only [c₁, c₂]; abel_nf at hsub ⊢; exact hsub
      have hrel₂ : -(Complex.I • c₁) + Complex.I • c₂ = 0 := by
        have hI2 : ((-Complex.I : ℂ) * Complex.I) = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
        have hI2' : (Complex.I * (-Complex.I : ℂ)) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        have hexp1 : (W.u j i + Complex.I • W.u l i) *
              (star (W.u j k) + (-Complex.I) • star (W.u l k)) =
            W.u j i * star (W.u j k) + (-Complex.I) • (W.u j i * star (W.u l k)) +
              Complex.I • (W.u l i * star (W.u j k)) + W.u l i * star (W.u l k) := by
          rw [mul_add, add_mul, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, hI2',
            one_smul]; abel
        have hexp2 : (star (W.u j k) + (-Complex.I) • star (W.u l k)) *
              (W.u j i + Complex.I • W.u l i) =
            W.u j i * star (W.u j k) + Complex.I • (star (W.u j k) * W.u l i) +
              (-Complex.I) • (star (W.u l k) * W.u j i) + W.u l i * star (W.u l k) := by
          rw [mul_add, add_mul, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, hI2,
            one_smul, ← hsame_row j i k, ← hsame_row l i k]; abel
        have hsub := sub_eq_zero.mpr (hexp1.symm.trans (heq₂.trans hexp2))
        dsimp only [c₁, c₂]; rw [smul_sub, smul_sub, neg_sub]
        simp only [neg_smul] at hsub ⊢; abel_nf at hsub ⊢; exact hsub
      have h2c₁ : ((2 : ℂ) * Complex.I) • c₁ = 0 := by
        have hcomb := congrArg (Complex.I • ·) hrel₁
        rw [smul_add, smul_zero] at hcomb
        calc ((2 : ℂ) * Complex.I) • c₁
            = Complex.I • c₁ + Complex.I • c₁ := by rw [← add_smul]; congr 1; ring
          _ = (Complex.I • c₁ + Complex.I • c₂) - (-(Complex.I • c₁) + Complex.I • c₂) := by abel
          _ = 0 := sub_eq_zero.mpr (hcomb.trans hrel₂.symm)
      have h2I_ne : ((2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      exact sub_eq_zero.mp ((inv_smul_smul₀ h2I_ne c₁).symm.trans (by rw [h2c₁, smul_zero]))
  have hpair_u (j l i k : Fin N) : W.u j i * W.u l k = W.u l k * W.u j i :=
    u_comm_of_real_sphere_comm W
      (fun x hx r t ↦ (hpoint_comm (fun m ↦ (x m : ℂ)) (by
        have h1 : (∑ m : Fin N, star ((x m : ℝ) : ℂ) * ((x m : ℝ) : ℂ)) =
            ((∑ m : Fin N, (x m) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [Complex.conj_ofReal, sq]
        rw [h1, hx, Complex.ofReal_one]) r t).1) j l i k
  exact mul_comm_of_dense_adjoin_comm W.dense_adjoin
    (by rintro _ ⟨j, i, rfl⟩ _ ⟨l, k, rfl⟩; exact hpair_u j l i k)
    (by rintro _ ⟨j, i, rfl⟩ _ ⟨l, k, rfl⟩; exact hpair_star j l i k) a b

lemma tmul_sum_comm_of_comm {A B : Type} [CommCStarAlgebra A] [CommCStarAlgebra B]
    {N : ℕ} (x y : Fin N → A) (v w : Fin N → B) :
    (∑ j : Fin N, SpatialTensorProduct.tmul A B (x j) (v j)) *
        (∑ l : Fin N, SpatialTensorProduct.tmul A B (y l) (w l)) =
      (∑ l : Fin N, SpatialTensorProduct.tmul A B (y l) (w l)) *
        (∑ j : Fin N, SpatialTensorProduct.tmul A B (x j) (v j)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, SpatialTensorProduct.tmul_mul_tmul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm (x l), mul_comm (v l)]

lemma isAffineSphereAction_commSphere_of_comm (N : ℕ) {B : Type} [CommCStarAlgebra B]
    (v : Matrix (Fin N) (Fin N) B) : IsAffineSphereAction (commSphereRels N) v := by
  rintro _ (⟨i, k, rfl⟩ | ⟨i, k, rfl⟩)
  · rw [map_sub, map_mul, map_mul, StarPolynomial.lift_X, StarPolynomial.lift_X, sub_eq_zero]
    exact tmul_sum_comm_of_comm (SubmanifoldAlgebra.coord N (commSphereRels N))
      (SubmanifoldAlgebra.coord N (commSphereRels N)) (fun j ↦ v j i) (fun l ↦ v l k)
  · rw [map_sub, map_mul, map_mul, map_star, StarPolynomial.lift_X,
      StarPolynomial.lift_X, sub_eq_zero]
    simp_rw [affineSphereTarget_def, star_sum, SpatialTensorProduct.star_tmul]
    exact tmul_sum_comm_of_comm (SubmanifoldAlgebra.coord N (commSphereRels N))
      (fun l ↦ star (SubmanifoldAlgebra.coord N (commSphereRels N) l))
      (fun j ↦ v j i) (fun l ↦ star (v l k))

lemma isAffineSphereAction_realCommSphere_of_comm (N : ℕ) {B : Type} [CommCStarAlgebra B]
    (v : Matrix (Fin N) (Fin N) B) (hsa : ∀ i j : Fin N, star (v i j) = v i j) :
    IsAffineSphereAction (realCommSphereRels N) v := by
  rintro _ (⟨i, rfl⟩ | (⟨i, k, rfl⟩ | ⟨i, k, rfl⟩))
  · rw [map_sub, map_star, StarPolynomial.lift_X, affineSphereTarget_def, star_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SpatialTensorProduct.star_tmul, hsa j i]
    have h := SubmanifoldAlgebra.lift_coord_eq_zero_of_mem (N := N) (R := realCommSphereRels N)
      (Or.inl ⟨j, rfl⟩)
    have hxj : SubmanifoldAlgebra.coord N (realCommSphereRels N) j =
        star (SubmanifoldAlgebra.coord N (realCommSphereRels N) j) :=
      sub_eq_zero.mp (by simpa only [map_sub, map_star, StarPolynomial.lift_X] using h)
    rw [← hxj]
  · rw [map_sub, map_mul, map_mul, StarPolynomial.lift_X, StarPolynomial.lift_X, sub_eq_zero]
    exact tmul_sum_comm_of_comm (SubmanifoldAlgebra.coord N (realCommSphereRels N))
      (SubmanifoldAlgebra.coord N (realCommSphereRels N)) (fun j ↦ v j i) (fun l ↦ v l k)
  · rw [map_sub, map_mul, map_mul, map_star, StarPolynomial.lift_X,
      StarPolynomial.lift_X, sub_eq_zero]
    simp_rw [affineSphereTarget_def, star_sum, SpatialTensorProduct.star_tmul]
    exact tmul_sum_comm_of_comm (SubmanifoldAlgebra.coord N (realCommSphereRels N))
      (fun l ↦ star (SubmanifoldAlgebra.coord N (realCommSphereRels N) l))
      (fun j ↦ v j i) (fun l ↦ star (v l k))

noncomputable instance instCommCStarAlgebraAffineIsoCommSphere (N : ℕ) :
    CommCStarAlgebra (AffineQuantumIsometryWoronowicz N (commSphereRels N)).A where
  mul_comm := mul_comm_of_affineSphereAction_commSphere
    (isAffineSphereAction_mkQuotient_affineIsometryIdeal N (commSphereRels N))

theorem mul_comm_of_affineSphereAction_realCommSphere {N : ℕ} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction (realCommSphereRels N) W.u) (a b : W.A) : a * b = b * a := by
  have hsa (j i : Fin N) : star (W.u j i) = W.u j i :=
    star_u_eq_of_selfAdjoint_subset subset_union_left
      (by rintro p _ (⟨m, rfl⟩ | (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩))
          · simp only [map_sub, map_star, StarPolynomial.lift_X]; split_ifs <;> simp
          · simp [mul_comm]
          · simp [mul_comm]) hact j i
  have hpair_u (j l i k : Fin N) : W.u j i * W.u l k = W.u l k * W.u j i := by
    refine u_comm_of_real_sphere_comm W (fun x hx r t ↦ ?_) j l i k
    let z : Fin N → ℂ := fun m ↦ (x m : ℂ)
    have hz1 : ∑ m : Fin N, star (z m) * z m = 1 := by
      have h1 : (∑ m : Fin N, star (z m) * z m) = ((∑ m : Fin N, (x m) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [z, Complex.conj_ofReal, sq]
      rw [h1, hx, Complex.ofReal_one]
    have hz_rel : ∀ f ∈ realCommSphereRels N, StarPolynomial.lift z f = 0 := by
      rintro _ (⟨m, rfl⟩ | (⟨p, q, rfl⟩ | ⟨p, q, rfl⟩)) <;> simp [z, Complex.conj_ofReal, mul_comm]
    let χ := SubmanifoldAlgebra.lift z hz1 (by simpa [mul_comm] using hz1) hz_rel
    let ψ := (SpatialTensorProduct.sliceLeftCharHom χ).comp
      (liftSphereCoaction W.isBiunitaryMatrix_u hact)
    have hψ (w : Fin N) : ψ (SubmanifoldAlgebra.coord N (realCommSphereRels N) w) =
        ∑ m : Fin N, (x m : ℂ) • W.u m w := by simp [ψ, affineSphereTarget_def, χ, z]
    have hmul := congrArg ψ (mul_comm
      (SubmanifoldAlgebra.coord N (realCommSphereRels N) r)
      (SubmanifoldAlgebra.coord N (realCommSphereRels N) t))
    rwa [map_mul, map_mul, hψ, hψ] at hmul
  exact mul_comm_of_dense_adjoin_comm W.dense_adjoin
    (by rintro _ ⟨j, i, rfl⟩ _ ⟨l, k, rfl⟩; exact hpair_u j l i k)
    (by rintro _ ⟨j, i, rfl⟩ _ ⟨l, k, rfl⟩; rw [hsa l k]; exact hpair_u j l i k) a b

noncomputable instance instCommCStarAlgebraAffineIsoRealCommSphere (N : ℕ) :
    CommCStarAlgebra (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).A where
  mul_comm := mul_comm_of_affineSphereAction_realCommSphere
    (isAffineSphereAction_mkQuotient_affineIsometryIdeal N (realCommSphereRels N))

/-- Canonical unital `*`-homomorphism `C(U_N) →⋆ₐ[ℂ] C(G^+(S^{N-1}_ℂ))` induced by
abelianization. -/
noncomputable def classicalUnitaryToAffineIso (N : ℕ) :
    (ClassicalUnitaryWoronowicz N).A →⋆ₐ[ℂ]
      (AffineQuantumIsometryWoronowicz N (commSphereRels N)).A :=
  (CStarAbelianization.lift (mkAffineIsometry N (commSphereRels N))).comp
    ((freeUnitaryAbelianizationEquiv N).symm.toStarAlgHom.comp
      (ContinuousMap.compStarAlgHom' ℂ ℂ
        ⟨fun U ↦ ⟨U, Subgroup.mem_top U⟩, continuous_id.subtype_mk _⟩))

@[simp]
theorem classicalUnitaryToAffineIso_u (N : ℕ) (i j : Fin N) :
    classicalUnitaryToAffineIso N ((ClassicalUnitaryWoronowicz N).u i j) =
      (AffineQuantumIsometryWoronowicz N (commSphereRels N)).u i j := by
  let univToCl : (ClassicalUnitaryWoronowicz N).A →⋆ₐ[ℂ] C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
    ContinuousMap.compStarAlgHom' ℂ ℂ ⟨fun U ↦ ⟨U, Subgroup.mem_top U⟩, continuous_id.subtype_mk _⟩
  have hmap_mk : (freeUnitaryAbelianizationEquiv N)
      (CStarAbelianization.mk _ (FreeUnitaryAlgebra.u N i j)) =
      univToCl ((ClassicalUnitaryWoronowicz N).u i j) :=
    (CStarAbelianization.lift_mk _ _).trans ((FreeUnitaryAlgebra.lift_u _ _ i j).trans rfl)
  change CStarAbelianization.lift (mkAffineIsometry N (commSphereRels N))
    ((freeUnitaryAbelianizationEquiv N).symm (univToCl ((ClassicalUnitaryWoronowicz N).u i j))) = _
  rw [← hmap_mk, StarAlgEquiv.symm_apply_apply]; exact CStarAbelianization.lift_mk _ _

noncomputable instance instCommCStarAlgebraClassicalMatrix {N : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    [IsClosed (G : Set (Matrix.unitaryGroup (Fin N) ℂ))] :
    CommCStarAlgebra (ClassicalMatrixWoronowicz G).A where
  mul_comm (a b : C(G, ℂ)) := mul_comm a b

/-- Canonical quotient `*`-homomorphism `C(U_N^+) →⋆ₐ[ℂ] C(U_N)`. -/
noncomputable def freeToClassicalUnitaryHom (N : ℕ) :
    FreeUnitaryAlgebra N →⋆ₐ[ℂ] (ClassicalUnitaryWoronowicz N).A :=
  FreeUnitaryAlgebra.lift (ClassicalUnitaryWoronowicz N).u
    (ClassicalUnitaryWoronowicz N).isBiunitaryMatrix_u

@[simp]
theorem freeToClassicalUnitaryHom_u (N : ℕ) (i j : Fin N) :
    freeToClassicalUnitaryHom N (FreeUnitaryAlgebra.u N i j) =
      (ClassicalUnitaryWoronowicz N).u i j :=
  FreeUnitaryAlgebra.lift_u _ _ i j

lemma isAffineSphereAction_classicalUnitary (N : ℕ) :
    IsAffineSphereAction (commSphereRels N) (ClassicalUnitaryWoronowicz N).u :=
  isAffineSphereAction_commSphere_of_comm N (ClassicalUnitaryWoronowicz N).u

/-- Universal lift `C(G^+(S^{N-1}_ℂ)) →⋆ₐ[ℂ] C(U_N)` from the affine quantum isometry group. -/
noncomputable def affineIsoToClassicalUnitary (N : ℕ) :
    (AffineQuantumIsometryWoronowicz N (commSphereRels N)).A →⋆ₐ[ℂ]
      (ClassicalUnitaryWoronowicz N).A :=
  affineIsometryLift (W := ClassicalUnitaryWoronowicz N)
    (freeToClassicalUnitaryHom N) (freeToClassicalUnitaryHom_u N)
    (isAffineSphereAction_classicalUnitary N)

lemma classicalUnitary_left_inv (N : ℕ) :
    (classicalUnitaryToAffineIso N).comp (affineIsoToClassicalUnitary N) = .id ℂ _ :=
  (AffineQuantumIsometryWoronowicz N (commSphereRels N)).hom_ext fun i j ↦
    (congrArg (classicalUnitaryToAffineIso N)
      (affineIsometryLift_u (W := ClassicalUnitaryWoronowicz N) _ _ _ i j)).trans
      (classicalUnitaryToAffineIso_u N i j)

lemma classicalUnitary_right_inv (N : ℕ) :
    (affineIsoToClassicalUnitary N).comp (classicalUnitaryToAffineIso N) = .id ℂ _ :=
  (ClassicalUnitaryWoronowicz N).hom_ext fun i j ↦
    (congrArg (affineIsoToClassicalUnitary N) (classicalUnitaryToAffineIso_u N i j)).trans
      (affineIsometryLift_u (W := ClassicalUnitaryWoronowicz N) _ _ _ i j)

/-- **Quantum Isometry Group of `S^{N-1}_ℂ`**: `C(G^+(S^{N-1}_ℂ)) ≃⋆ₐ[ℂ] C(U_N)`. -/
noncomputable def affineIsometryEquivClassicalUnitary (N : ℕ) :
    (AffineQuantumIsometryWoronowicz N (commSphereRels N)).A ≃⋆ₐ[ℂ]
      (ClassicalUnitaryWoronowicz N).A :=
  StarAlgEquiv.ofStarAlgHom (affineIsoToClassicalUnitary N) (classicalUnitaryToAffineIso N)
    (classicalUnitary_left_inv N) (classicalUnitary_right_inv N)

lemma isOrthogonalCoordMatrix_affineIsoRealCommSphere (N : ℕ) :
    IsOrthogonalCoordMatrix (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).u :=
  isOrthogonalCoordMatrix_of_star_eq _
    (star_u_eq_of_selfAdjoint_subset subset_union_left
      (by rintro p _ (⟨m, rfl⟩ | (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩))
          · simp only [map_sub, map_star, StarPolynomial.lift_X]; split_ifs <;> simp
          · simp [mul_comm]
          · simp [mul_comm])
      (isAffineSphereAction_mkQuotient_affineIsometryIdeal N (realCommSphereRels N)))

/-- Canonical unital `*`-homomorphism `C(O_N) →⋆ₐ[ℂ] C(G^+(S^{N-1}_ℝ))` induced by
abelianization. -/
noncomputable def classicalOrthogonalToAffineIso (N : ℕ) :
    (ClassicalOrthogonalWoronowicz N).A →⋆ₐ[ℂ]
      (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).A :=
  (CStarAbelianization.lift
    (FreeOrthogonalAlgebra.lift _ (isOrthogonalCoordMatrix_affineIsoRealCommSphere N))).comp
    (freeOrthogonalAbelianizationEquiv N).symm.toStarAlgHom

@[simp]
theorem classicalOrthogonalToAffineIso_u (N : ℕ) (i j : Fin N) :
    classicalOrthogonalToAffineIso N ((ClassicalOrthogonalWoronowicz N).u i j) =
      (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).u i j := by
  have hmap_mk : (freeOrthogonalAbelianizationEquiv N)
      (CStarAbelianization.mk _ (FreeOrthogonalAlgebra.u N i j)) =
      (ClassicalOrthogonalWoronowicz N).u i j :=
    (CStarAbelianization.lift_mk _ _).trans ((FreeOrthogonalAlgebra.lift_u _ _ i j).trans rfl)
  change CStarAbelianization.lift _ ((freeOrthogonalAbelianizationEquiv N).symm _) = _
  rw [← hmap_mk, StarAlgEquiv.symm_apply_apply, CStarAbelianization.lift_mk,
    FreeOrthogonalAlgebra.lift_u]

/-- Canonical quotient `*`-homomorphism `C(U_N^+) →⋆ₐ[ℂ] C(O_N)`. -/
noncomputable def freeToClassicalOrthogonalHom (N : ℕ) :
    FreeUnitaryAlgebra N →⋆ₐ[ℂ] (ClassicalOrthogonalWoronowicz N).A :=
  FreeUnitaryAlgebra.lift (ClassicalOrthogonalWoronowicz N).u
    (ClassicalOrthogonalWoronowicz N).isBiunitaryMatrix_u

@[simp]
theorem freeToClassicalOrthogonalHom_u (N : ℕ) (i j : Fin N) :
    freeToClassicalOrthogonalHom N (FreeUnitaryAlgebra.u N i j) =
      (ClassicalOrthogonalWoronowicz N).u i j :=
  FreeUnitaryAlgebra.lift_u _ _ i j

lemma isAffineSphereAction_classicalOrthogonal (N : ℕ) :
    IsAffineSphereAction (realCommSphereRels N) (ClassicalOrthogonalWoronowicz N).u :=
  isAffineSphereAction_realCommSphere_of_comm N (ClassicalOrthogonalWoronowicz N).u
    (fun i j ↦ ContinuousMap.ext fun g ↦ g.2 i j)

/-- Universal lift `C(G^+(S^{N-1}_ℝ)) →⋆ₐ[ℂ] C(O_N)` from the affine quantum isometry group. -/
noncomputable def affineIsoToClassicalOrthogonal (N : ℕ) :
    (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).A →⋆ₐ[ℂ]
      (ClassicalOrthogonalWoronowicz N).A :=
  affineIsometryLift (W := ClassicalOrthogonalWoronowicz N)
    (freeToClassicalOrthogonalHom N) (freeToClassicalOrthogonalHom_u N)
    (isAffineSphereAction_classicalOrthogonal N)

lemma classicalOrthogonal_left_inv (N : ℕ) :
    (classicalOrthogonalToAffineIso N).comp (affineIsoToClassicalOrthogonal N) = .id ℂ _ :=
  (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).hom_ext fun i j ↦
    (congrArg (classicalOrthogonalToAffineIso N)
      (affineIsometryLift_u (W := ClassicalOrthogonalWoronowicz N) _ _ _ i j)).trans
      (classicalOrthogonalToAffineIso_u N i j)

lemma classicalOrthogonal_right_inv (N : ℕ) :
    (affineIsoToClassicalOrthogonal N).comp (classicalOrthogonalToAffineIso N) = .id ℂ _ :=
  (ClassicalOrthogonalWoronowicz N).hom_ext fun i j ↦
    (congrArg (affineIsoToClassicalOrthogonal N) (classicalOrthogonalToAffineIso_u N i j)).trans
      (affineIsometryLift_u (W := ClassicalOrthogonalWoronowicz N) _ _ _ i j)

/-- **Quantum Isometry Group of `S^{N-1}_ℝ`**: `C(G^+(S^{N-1}_ℝ)) ≃⋆ₐ[ℂ] C(O_N)`. -/
noncomputable def affineIsometryEquivClassicalOrthogonal (N : ℕ) :
    (AffineQuantumIsometryWoronowicz N (realCommSphereRels N)).A ≃⋆ₐ[ℂ]
      (ClassicalOrthogonalWoronowicz N).A :=
  StarAlgEquiv.ofStarAlgHom (affineIsoToClassicalOrthogonal N) (classicalOrthogonalToAffineIso N)
    (classicalOrthogonal_left_inv N) (classicalOrthogonal_right_inv N)

end CStarAlgebra
