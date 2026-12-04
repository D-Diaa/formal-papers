module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.AbelianProjection

/-!
# Type I Central Decomposition and Matrix Coordinates

Building on the projection lattice, central cover, and abelian projection comparison theory in
`PaperLib.Topology.LocallyCompactGroupLie.Plancherel.AbelianProjection`, this module proves the
Cantor–Schröder–Bernstein equivalence theorem for projections in a von Neumann algebra, establishes
the central Type $\mathrm{I}_d$ decomposition (`TopologicalGroup.Plancherel.TypeIDecomp`,
`TopologicalGroup.Plancherel.exists_typeIDecomp`) of any Type I von Neumann algebra on a
separable complex Hilbert space, and constructs the central lifting and matrix-coordinate
homomorphisms (`centralLift`, `matrixCoord`) onto the center of the algebra.

## Main declarations

- `TopologicalGroup.Plancherel.cantor_schroder_bernstein`: Cantor–Schröder–Bernstein theorem for
  projections in a concrete von Neumann algebra.
- `TopologicalGroup.Plancherel.TypeIDecomp`, `TopologicalGroup.Plancherel.exists_typeIDecomp`:
  central Type $\mathrm{I}_d$ ($d \in \mathbb{N}_{\ge 1} \cup \{\infty\}$) decomposition of a
  Type I von Neumann algebra on a separable Hilbert space into families of equivalent orthogonal
  abelian projections.
- `TopologicalGroup.Plancherel.TypeIDecomp.centralLift`,
  `TopologicalGroup.Plancherel.TypeIDecomp.matrixCoord`: central lifting from the abelian corner
  and matrix-coordinate maps $M \to Z(M)$ with norm bounds, adjoint symmetry, and strong-sum
  matrix multiplication and Parseval identities.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace TopologicalGroup

namespace Plancherel

section TypeIDecompSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma mul_apply_eq_comp' (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl

private lemma inner_star_apply (A : H →L[ℂ] H) (x y : H) :
    ⟪x, (star A) y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-! ### Cantor–Schröder–Bernstein Theorem for Projections -/

/-- **Cantor–Schröder–Bernstein for von Neumann algebra projections**: if $q \le p$ are projections
in $M$ and $w \in M$ is a partial isometry with $w^* w = p$ and $w w^* \le q$, then $p$ and $q$ are
Murray–von Neumann equivalent in $M$. -/
theorem cantor_schroder_bernstein {M : VonNeumannAlgebra H} {p q w : H →L[ℂ] H}
    (hp : p ∈ M) (hq : q ∈ M) (hw : w ∈ M)
    (hp_proj : IsStarProjection p) (hq_proj : IsStarProjection q)
    (hqp : q * p = q) (hinit : star w * w = p) (hfin_le : (w * star w) * q = w * star w) :
    ∃ U : H →L[ℂ] H, U ∈ M ∧ star U * U = p ∧ U * star U = q := by
  have hfin_proj : IsStarProjection (w * star w) := by
    rw [isStarProjection_iff_clm]
    refine ⟨?_, by rw [star_mul, star_star]⟩
    calc (w * star w) * (w * star w) = w * (star w * w) * star w := by simp only [mul_assoc]
      _ = (w * p) * star w := by rw [hinit]
      _ = w * star w := by rw [partialIsometry_mul_init hp_proj hinit]
  have hqw : q * w = w := by
    have h1 : q * (w * star w) = w * star w := proj_mul_eq_right hfin_proj hq_proj hfin_le
    have h2 : (w * star w) * w = w := final_mul_partialIsometry hfin_proj rfl
    calc q * w = q * ((w * star w) * w) := by rw [h2]
      _ = (q * (w * star w)) * w := by rw [← mul_assoc]
      _ = w := by rw [h1, h2]
  have hstarw_q : star w * q = star w := by
    have h := congrArg star hqw
    rwa [star_mul, hq_proj.isSelfAdjoint.star_eq] at h
  have hwp : w * p = w := partialIsometry_mul_init hp_proj hinit
  have hpq : p * q = q := proj_mul_eq_right hq_proj hp_proj hqp
  let e : ℕ → (H →L[ℂ] H) := Nat.rec (p - q) (fun _ prev ↦ w * prev * star w)
  have he0 : e 0 = p - q := rfl
  have he_succ : ∀ n, e (n + 1) = w * e n * star w := fun _ ↦ rfl
  have he_props : ∀ n, e n ∈ M ∧ IsStarProjection (e n) ∧ e n * p = e n := by
    intro n
    induction n with
    | zero =>
      refine ⟨sub_mem hp hq, isStarProjection_sub_of_le hq_proj hp_proj hqp, ?_⟩
      rw [he0, sub_mul, hp_proj.isIdempotentElem.eq, hqp]
    | succ n ih =>
      rcases ih with ⟨hmem, hproj, hlep⟩
      refine ⟨mul_mem (mul_mem hw hmem) (star_mem hw), ?_, ?_⟩
      · rw [isStarProjection_iff_clm]
        refine ⟨?_, ?_⟩
        · calc (w * e n * star w) * (w * e n * star w)
              = w * (e n * (star w * w)) * e n * star w := by simp only [mul_assoc]
            _ = w * (e n * e n) * star w := by rw [hinit, hlep]; simp only [mul_assoc]
            _ = w * e n * star w := by rw [hproj.isIdempotentElem.eq]
        · simp only [he_succ, star_mul, star_star, hproj.isSelfAdjoint.star_eq, mul_assoc]
      · have hq_le : e (n + 1) * q = e (n + 1) := by
          rw [he_succ, mul_assoc, hstarw_q]
        calc e (n + 1) * p = (e (n + 1) * q) * p := by rw [hq_le]
          _ = e (n + 1) * (q * p) := by rw [mul_assoc]
          _ = e (n + 1) := by rw [hqp, hq_le]
  have he_succ_le_q : ∀ n, e (n + 1) * q = e (n + 1) := fun n ↦ by
    rw [he_succ, mul_assoc, hstarw_q]
  have he0_q : e 0 * q = 0 := by
    rw [he0, sub_mul, hpq, hq_proj.isIdempotentElem.eq, sub_self]
  have he_orth_lt : ∀ m k, e m * e (m + k + 1) = 0 := by
    intro m
    induction m with
    | zero =>
      intro k
      have hq_left : q * e (k + 1) = e (k + 1) :=
        proj_mul_eq_right (he_props (k + 1)).2.1 hq_proj (he_succ_le_q k)
      calc e 0 * e (0 + k + 1) = e 0 * (q * e (k + 1)) := by rw [zero_add, hq_left]
        _ = (e 0 * q) * e (k + 1) := by rw [← mul_assoc]
        _ = 0 := by rw [he0_q, zero_mul]
    | succ m ih =>
      intro k
      have hidx : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
      rw [hidx, he_succ m, he_succ (m + k + 1)]
      calc (w * e m * star w) * (w * e (m + k + 1) * star w)
          = w * (e m * (star w * w)) * e (m + k + 1) * star w := by simp only [mul_assoc]
        _ = w * (e m * e (m + k + 1)) * star w := by
            rw [hinit, (he_props m).2.2]; simp only [mul_assoc]
        _ = 0 := by rw [ih k, mul_zero, zero_mul]
  have he_orth : Pairwise fun i j ↦ e i * e j = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exact he_orth_lt i k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      exact proj_orth_symm (he_props j).2.1 (he_props (j + k + 1)).2.1 (he_orth_lt j k)
  set D : H →L[ℂ] H := projSup e
  have hD_mem : D ∈ M := projSup_mem fun n ↦ (he_props n).1
  have hD_proj : IsStarProjection D := isStarProjection_projSup e
  have hD_le_p : D * p = D :=
    projSup_le (fun n ↦ (he_props n).2.1) hp_proj (fun n ↦ (he_props n).2.2)
  have he0_le_D : e 0 * D = e 0 := projLe_projSup (fun n ↦ (he_props n).2.1) 0
  have hwD : w * D * star w = D - e 0 := by
    ext x
    have hsum_x : HasSum (fun n ↦ e n x) (D x) :=
      (hasSum_projSup_of_orth (fun n ↦ (he_props n).2.1) he_orth x).1
    have hsum_shift : HasSum (fun n ↦ e (n + 1) x) (D x - e 0 x) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hsum_x
      simpa only [Finset.sum_range_one] using h1
    have hsum_conj : HasSum (fun n ↦ e (n + 1) x) ((w * D * star w) x) := by
      have h1 : HasSum (fun n ↦ e n (star w x)) (D (star w x)) :=
        (hasSum_projSup_of_orth (fun n ↦ (he_props n).2.1) he_orth (star w x)).1
      simpa only [Function.comp_def, he_succ, mul_apply_eq_comp'] using h1.map w w.continuous
    exact hsum_conj.unique hsum_shift
  set R : H →L[ℂ] H := p - D
  have hR_mem : R ∈ M := sub_mem hp hD_mem
  have hR_proj : IsStarProjection R := isStarProjection_sub_of_le hD_proj hp_proj hD_le_p
  have hR_le_p : R * p = R := by rw [sub_mul, hp_proj.isIdempotentElem.eq, hD_le_p]
  have hD_R : D * R = 0 := by
    rw [mul_sub, hD_le_p, hD_proj.isIdempotentElem.eq, sub_self]
  have hR_D : R * D = 0 := proj_orth_symm hD_proj hR_proj hD_R
  have he0_R : e 0 * R = 0 := by
    calc e 0 * R = (e 0 * D) * R := by rw [he0_le_D]
      _ = e 0 * (D * R) := by rw [mul_assoc]
      _ = 0 := by rw [hD_R, mul_zero]
  have hR_e0 : R * e 0 = 0 := proj_orth_symm (he_props 0).2.1 hR_proj he0_R
  have hR_le_q : R * q = R := by
    have h1 : R * (p - q) = 0 := hR_e0
    rw [mul_sub, hR_le_p, sub_eq_zero] at h1
    exact h1.symm
  have hwD_proj : IsStarProjection (w * D * star w) := by
    rw [hwD]; exact isStarProjection_sub_of_le (he_props 0).2.1 hD_proj he0_le_D
  have hR_wD : R * (w * D) = 0 := by
    have h1 : (w * D * star w) * (w * D) = w * D := by
      calc (w * D * star w) * (w * D) = w * (D * (star w * w)) * D := by simp only [mul_assoc]
        _ = w * (D * D) := by rw [hinit, hD_le_p, mul_assoc]
        _ = w * D := by rw [hD_proj.isIdempotentElem.eq]
    have h2 : R * (w * D * star w) = 0 := by
      rw [hwD, mul_sub, hR_D, hR_e0, sub_self]
    calc R * (w * D) = R * ((w * D * star w) * (w * D)) := by rw [h1]
      _ = (R * (w * D * star w)) * (w * D) := by rw [← mul_assoc]
      _ = 0 := by rw [h2, zero_mul]
  have hDw_R : D * star w * R = 0 := by
    have h := congrArg star hR_wD
    simpa only [star_mul, star_zero, hD_proj.isSelfAdjoint.star_eq,
      hR_proj.isSelfAdjoint.star_eq, mul_assoc] using h
  refine ⟨w * D + R, add_mem (mul_mem hw hD_mem) hR_mem, ?_, ?_⟩
  · have hstarU : star (w * D + R) = D * star w + R := by
      rw [star_add, star_mul, hD_proj.isSelfAdjoint.star_eq, hR_proj.isSelfAdjoint.star_eq]
    rw [hstarU, add_mul, mul_add, mul_add]
    have h1 : (D * star w) * (w * D) = D := by
      calc (D * star w) * (w * D) = D * (star w * w) * D := by simp only [mul_assoc]
        _ = D * D := by rw [hinit, hD_le_p]
        _ = D := hD_proj.isIdempotentElem.eq
    rw [h1, hDw_R, hR_wD, hR_proj.isIdempotentElem.eq, add_zero, zero_add]
    exact add_sub_cancel D p
  · have hstarU : star (w * D + R) = D * star w + R := by
      rw [star_add, star_mul, hD_proj.isSelfAdjoint.star_eq, hR_proj.isSelfAdjoint.star_eq]
    rw [hstarU, add_mul, mul_add, mul_add]
    have h1 : (w * D) * (D * star w) = D - e 0 := by
      calc (w * D) * (D * star w) = w * (D * D) * star w := by simp only [mul_assoc]
        _ = w * D * star w := by rw [hD_proj.isIdempotentElem.eq]
        _ = D - e 0 := hwD
    have h2 : (w * D) * R = 0 := by rw [mul_assoc, hD_R, mul_zero]
    have h3 : R * (D * star w) = 0 := by rw [← mul_assoc, hR_D, zero_mul]
    rw [h1, h2, h3, hR_proj.isIdempotentElem.eq, add_zero, zero_add]
    change (D - (p - q)) + (p - D) = q
    abel

/-! ### Central Type I Decomposition -/

/-- A complete central Type $\mathrm{I}_d$ ($d \in \mathbb{N}_{\ge 1} \cup \{\infty\}$)
decomposition of a concrete von Neumann algebra $M$: mutually orthogonal central projections $z_d$
summing to $1$, each decomposed as the supremum of a family $(p_{d,j})_{j \in \mathrm{DimIdx}\,d}$
of pairwise orthogonal abelian projections with central cover $z_d$, linked to the base projection
$p_{d,0}$ by partial isometries $u_{d,j} \in M$. -/
structure TypeIDecomp (M : VonNeumannAlgebra H) where
  /-- Central projection onto the homogeneous Type $\mathrm{I}_d$ summand. -/
  z : Option ℕ → (H →L[ℂ] H)
  /-- Pairwise orthogonal abelian projections summing to `z d`. -/
  p : ∀ d : Option ℕ, DimIdx d → (H →L[ℂ] H)
  /-- Partial isometries in `M` linking `p d (dimIdxZero d)` to `p d j`. -/
  u : ∀ d : Option ℕ, DimIdx d → (H →L[ℂ] H)
  z_mem_center : ∀ d, z d ∈ M.center
  z_proj : ∀ d, IsStarProjection (z d)
  z_orth : Pairwise fun d₁ d₂ ↦ z d₁ * z d₂ = 0
  z_sup : projSup z = 1
  p_abelian : ∀ d j, IsAbelianProj M (p d j)
  p_orth : ∀ d, Pairwise fun i j ↦ p d i * p d j = 0
  p_sup : ∀ d, projSup (p d) = z d
  p_centralCover : ∀ d j, centralCover M (p d j) = z d
  u_mem : ∀ d j, u d j ∈ M
  u_init : ∀ d j, star (u d j) * u d j = p d (dimIdxZero d)
  u_fin : ∀ d j, u d j * star (u d j) = p d j
  u_zero : ∀ d, u d (dimIdxZero d) = p d (dimIdxZero d)

/-- Auxiliary state for greedy extraction of pairwise orthogonal abelian projections. -/
private structure AbelianStep (M : VonNeumannAlgebra H) where
  r : H →L[ℂ] H
  r_mem : r ∈ M
  r_proj : IsStarProjection r

/-- Next step of greedy abelian projection extraction from a Type I von Neumann algebra. -/
private noncomputable def nextAbelianStep {M : VonNeumannAlgebra H} (hI : M.IsTypeI)
    (s : AbelianStep M) : AbelianStep M :=
  let h := exists_abelian_of_isTypeI hI s.r_mem s.r_proj
  { r := s.r - h.choose
    r_mem := sub_mem s.r_mem h.choose_spec.1.1
    r_proj := isStarProjection_sub_of_le h.choose_spec.1.2.1 s.r_proj h.choose_spec.2.1 }

/-- Helper lemma: `projSup` of a finite pairwise orthogonal family equals its `Finset.sum`. -/
private lemma projSup_fintype_of_orth {ι : Type*} [Fintype ι] {p : ι → (H →L[ℂ] H)}
    (hp : ∀ i, IsStarProjection (p i)) (horth : Pairwise fun i j ↦ p i * p j = 0) :
    projSup p = ∑ i : ι, p i := by
  ext x
  have h1 : HasSum (fun i ↦ p i x) (projSup p x) := (hasSum_projSup_of_orth hp horth x).1
  have h2 : HasSum (fun i ↦ p i x) (∑ i : ι, p i x) := hasSum_fintype _
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact h1.unique h2

/-- Helper lemma: the supremum of two mutually orthogonal families is the sum of their suprema. -/
private lemma projSup_sum_elim_of_orth {ι₁ ι₂ : Type*} {p₁ : ι₁ → (H →L[ℂ] H)}
    {p₂ : ι₂ → (H →L[ℂ] H)} (hp₁ : ∀ i, IsStarProjection (p₁ i))
    (hp₂ : ∀ j, IsStarProjection (p₂ j))
    (horth₁ : Pairwise fun i j ↦ p₁ i * p₁ j = 0)
    (horth₂ : Pairwise fun i j ↦ p₂ i * p₂ j = 0)
    (hcross : ∀ i j, p₁ i * p₂ j = 0) :
    projSup (Sum.elim p₁ p₂) = projSup p₁ + projSup p₂ := by
  have hp : ∀ k : ι₁ ⊕ ι₂, IsStarProjection (Sum.elim p₁ p₂ k) := fun k ↦ by
    cases k with
    | inl i => exact hp₁ i
    | inr j => exact hp₂ j
  have horth_sup : projSup p₁ * projSup p₂ = 0 := by
    ext x
    have h2 : HasSum (fun j ↦ projSup p₁ (p₂ j x)) (projSup p₁ (projSup p₂ x)) := by
      simpa only [Function.comp_def] using
        ((hasSum_projSup_of_orth hp₂ horth₂ x).1).map (projSup p₁) (projSup p₁).continuous
    have hzero : ∀ j, projSup p₁ (p₂ j x) = 0 := fun j ↦ by
      have h1 : HasSum (fun i ↦ p₁ i (p₂ j x)) (projSup p₁ (p₂ j x)) :=
        (hasSum_projSup_of_orth hp₁ horth₁ (p₂ j x)).1
      have h0 : ∀ i, p₁ i (p₂ j x) = 0 := fun i ↦
        congrArg (fun T : H →L[ℂ] H ↦ T x) (hcross i j)
      simp_rw [h0] at h1
      exact h1.unique hasSum_zero
    simp_rw [hzero] at h2
    exact h2.unique hasSum_zero
  have hsum_proj : IsStarProjection (projSup p₁ + projSup p₂) :=
    (isStarProjection_projSup p₁).add (isStarProjection_projSup p₂) horth_sup
  have hle1 : projSup (Sum.elim p₁ p₂) * (projSup p₁ + projSup p₂) = projSup (Sum.elim p₁ p₂) := by
    refine projSup_le hp hsum_proj fun k ↦ ?_
    cases k with
    | inl i =>
      have hi1 : p₁ i * projSup p₁ = p₁ i := projLe_projSup hp₁ i
      have hi2 : p₁ i * projSup p₂ = 0 := by
        calc p₁ i * projSup p₂ = (p₁ i * projSup p₁) * projSup p₂ := by rw [hi1]
          _ = p₁ i * (projSup p₁ * projSup p₂) := by rw [mul_assoc]
          _ = 0 := by rw [horth_sup, mul_zero]
      change p₁ i * (projSup p₁ + projSup p₂) = p₁ i
      rw [mul_add, hi1, hi2, add_zero]
    | inr j =>
      have hj2 : p₂ j * projSup p₂ = p₂ j := projLe_projSup hp₂ j
      have hj1 : p₂ j * projSup p₁ = 0 := by
        have horth_symm := proj_orth_symm (isStarProjection_projSup p₁)
          (isStarProjection_projSup p₂) horth_sup
        calc p₂ j * projSup p₁ = (p₂ j * projSup p₂) * projSup p₁ := by rw [hj2]
          _ = p₂ j * (projSup p₂ * projSup p₁) := by rw [mul_assoc]
          _ = 0 := by rw [horth_symm, mul_zero]
      change p₂ j * (projSup p₁ + projSup p₂) = p₂ j
      rw [mul_add, hj1, hj2, zero_add]
  have hle2 : (projSup p₁ + projSup p₂) * projSup (Sum.elim p₁ p₂) = projSup p₁ + projSup p₂ := by
    have h1 : projSup p₁ * projSup (Sum.elim p₁ p₂) = projSup p₁ :=
      projSup_le hp₁ (isStarProjection_projSup _) fun i ↦ projLe_projSup hp (Sum.inl i)
    have h2 : projSup p₂ * projSup (Sum.elim p₁ p₂) = projSup p₂ :=
      projSup_le hp₂ (isStarProjection_projSup _) fun j ↦ projLe_projSup hp (Sum.inr j)
    rw [add_mul, h1, h2]
  exact hle1.symm.trans (proj_mul_eq_right hsum_proj (isStarProjection_projSup _) hle2)

/-- Greedy extraction of a decreasing projection sequence $r_k$ and pairwise orthogonal abelian
projections $a_k \le r_k$ with $\mathrm{centralCover}(a_k) = \mathrm{centralCover}(r_k)$. -/
private lemma exists_greedy_abelian_seq {M : VonNeumannAlgebra H} (hI : M.IsTypeI) :
    ∃ (r a : ℕ → (H →L[ℂ] H)),
      (∀ k, r k ∈ M ∧ IsStarProjection (r k)) ∧
      (∀ k, IsAbelianProj M (a k)) ∧
      (∀ k, centralCover M (a k) = centralCover M (r k)) ∧
      (r 0 = 1) ∧
      (∀ {i j}, i ≤ j → r j * r i = r j) ∧
      (Pairwise fun i j ↦ a i * a j = 0) ∧
      (∀ n, (∑ i ∈ Finset.range n, a i) + r n = 1) := by
  let st : ℕ → AbelianStep M :=
    Nat.rec ⟨1, one_mem M, isStarProjection_one_clm⟩ (fun _ s ↦ nextAbelianStep hI s)
  let r : ℕ → (H →L[ℂ] H) := fun k ↦ (st k).r
  have hr_mem : ∀ k, r k ∈ M := fun k ↦ (st k).r_mem
  have hr_proj : ∀ k, IsStarProjection (r k) := fun k ↦ (st k).r_proj
  let a : ℕ → (H →L[ℂ] H) := fun k ↦
    (exists_abelian_of_isTypeI hI (st k).r_mem (st k).r_proj).choose
  have ha_ab : ∀ k, IsAbelianProj M (a k) := fun k ↦
    (exists_abelian_of_isTypeI hI (st k).r_mem (st k).r_proj).choose_spec.1
  have ha_le_r : ∀ k, a k * r k = a k := fun k ↦
    (exists_abelian_of_isTypeI hI (st k).r_mem (st k).r_proj).choose_spec.2.1
  have ha_cov : ∀ k, centralCover M (a k) = centralCover M (r k) := fun k ↦
    (exists_abelian_of_isTypeI hI (st k).r_mem (st k).r_proj).choose_spec.2.2
  have hr_zero : r 0 = 1 := rfl
  have hr_succ : ∀ k, r (k + 1) = r k - a k := fun _ ↦ rfl
  have hr_step_le : ∀ k, r (k + 1) * r k = r (k + 1) := fun k ↦ by
    rw [hr_succ, sub_mul, (hr_proj k).isIdempotentElem.eq, ha_le_r k]
  have hr_mono : ∀ {i j}, i ≤ j → r j * r i = r j := by
    intro i j hij
    induction hij with
    | refl => exact (hr_proj i).isIdempotentElem.eq
    | @step m _ ih =>
      calc r (m + 1) * r i = (r (m + 1) * r m) * r i := by rw [hr_step_le m]
        _ = r (m + 1) * (r m * r i) := by rw [mul_assoc]
        _ = r (m + 1) := by rw [ih, hr_step_le m]
  have ha_orth : Pairwise fun i j ↦ a i * a j = 0 := by
    have hlt : ∀ {i j}, i < j → a i * a j = 0 := fun {i j} hij ↦ by
      have ha_r_next : a i * r (i + 1) = 0 := by
        rw [hr_succ, mul_sub, ha_le_r i, (ha_ab i).2.1.isIdempotentElem.eq, sub_self]
      have hrj' : r (i + 1) * r j = r j :=
        proj_mul_eq_right (hr_proj j) (hr_proj (i + 1)) (hr_mono hij)
      have haj' : r j * a j = a j := proj_mul_eq_right (ha_ab j).2.1 (hr_proj j) (ha_le_r j)
      calc a i * a j = a i * (r j * a j) := by rw [haj']
        _ = a i * ((r (i + 1) * r j) * a j) := by rw [hrj']
        _ = (a i * r (i + 1)) * (r j * a j) := by simp only [mul_assoc]
        _ = 0 := by rw [ha_r_next, zero_mul]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact proj_orth_symm (ha_ab j).2.1 (ha_ab i).2.1 (hlt h)
  have hsum_r : ∀ n, (∑ i ∈ Finset.range n, a i) + r n = 1 := by
    intro n
    induction n with
    | zero => simp [hr_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, hr_succ, add_sub_cancel, ih]
  exact ⟨r, a, fun k ↦ ⟨hr_mem k, hr_proj k⟩, ha_ab, ha_cov, hr_zero, hr_mono, ha_orth, hsum_r⟩

/-- Hilbert's hotel + Cantor–Schröder–Bernstein decomposition of a Type $\mathrm{I}_\infty$ central
summand $z_\infty$: given a countably infinite orthogonal family $b_k$ of abelian projections with
central cover $z_\infty$, produces an orthogonal family $p_k$ of abelian projections with central
cover $z_\infty$ and $\bigvee_k p_k = z_\infty$. -/
private lemma exists_infinite_abelian_decomp [TopologicalSpace.SeparableSpace H]
    {M : VonNeumannAlgebra H} (hI : M.IsTypeI) {zInf : H →L[ℂ] H}
    (hz_mem : zInf ∈ M.center) (hz_proj : IsStarProjection zInf)
    (b : ℕ → (H →L[ℂ] H)) (hb_ab : ∀ k, IsAbelianProj M (b k))
    (hb_orth : Pairwise fun i j ↦ b i * b j = 0)
    (hb_cov : ∀ k, centralCover M (b k) = zInf) :
    ∃ pInf : ℕ → (H →L[ℂ] H),
      (∀ k, IsAbelianProj M (pInf k)) ∧
      (Pairwise fun i j ↦ pInf i * pInf j = 0) ∧
      (∀ k, centralCover M (pInf k) = zInf) ∧
      projSup pInf = zInf := by
  classical
  have hb_le_z : ∀ k, b k * zInf = b k := fun k ↦ by
    rw [← hb_cov k]; exact projLe_centralCover (hb_ab k).2.1
  set B : H →L[ℂ] H := projSup b
  have hB_mem : B ∈ M := projSup_mem fun k ↦ (hb_ab k).1
  have hB_proj : IsStarProjection B := isStarProjection_projSup b
  have hB_le_z : B * zInf = B := projSup_le (fun k ↦ (hb_ab k).2.1) hz_proj hb_le_z
  set rInf : H →L[ℂ] H := zInf - B
  have hrInf_mem : rInf ∈ M := sub_mem (M.center_le hz_mem) hB_mem
  have hrInf_proj : IsStarProjection rInf := isStarProjection_sub_of_le hB_proj hz_proj hB_le_z
  have hrInf_le_z : rInf * zInf = rInf := by
    rw [sub_mul, hz_proj.isIdempotentElem.eq, hB_le_z]
  let P_inf : Set (Set (H →L[ℂ] H)) :=
    {S | (∀ e ∈ S, IsAbelianProj M e ∧ e ≠ 0 ∧ e * rInf = e) ∧
        (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ * e₂ = 0)}
  have hchain_inf : ∀ ch ⊆ P_inf, IsChain (· ⊆ ·) ch → ∃ ub ∈ P_inf, ∀ s ∈ ch, s ⊆ ub := by
    intro ch hch hchain
    refine ⟨⋃₀ ch, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro e ⟨s, hs, hes⟩; exact (hch hs).1 e hes
    · rintro e₁ ⟨s₁, hs₁, he₁⟩ e₂ ⟨s₂, hs₂, he₂⟩ hne
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact (hch hs₂).2 e₁ (h12 he₁) e₂ he₂ hne
      · exact (hch hs₁).2 e₁ he₁ e₂ (h21 he₂) hne
  obtain ⟨Sinf, hSinf_P, hSinf_max⟩ := zorn_subset P_inf hchain_inf
  have hSinf_orth : Pairwise fun e₁ e₂ : Sinf ↦ e₁.1 * e₂.1 = 0 := fun e₁ e₂ hne ↦
    hSinf_P.2 e₁.1 e₁.2 e₂.1 e₂.2 fun h ↦ hne (Subtype.ext h)
  have hSinf_sup : projSup (fun e : Sinf ↦ e.1) = rInf := by
    set E := projSup (fun e : Sinf ↦ e.1)
    have hE_mem : E ∈ M := projSup_mem fun e ↦ (hSinf_P.1 e.1 e.2).1.1
    have hE_proj : IsStarProjection E := isStarProjection_projSup _
    have hE_le : E * rInf = E :=
      projSup_le (fun e ↦ (hSinf_P.1 e.1 e.2).1.2.1) hrInf_proj (fun e ↦ (hSinf_P.1 e.1 e.2).2.2)
    by_contra hne
    set rem := rInf - E
    have hrem_ne : rem ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    have hrem_mem : rem ∈ M := sub_mem hrInf_mem hE_mem
    have hrem_proj : IsStarProjection rem := isStarProjection_sub_of_le hE_proj hrInf_proj hE_le
    obtain ⟨f, hf_ab, hf_le_rem, hf_cov⟩ := exists_abelian_of_isTypeI hI hrem_mem hrem_proj
    have hf_ne : f ≠ 0 := fun h0 ↦ hrem_ne <| by
      rw [h0, centralCover_zero] at hf_cov
      exact (centralCover_eq_zero_iff hrem_mem hrem_proj).mp hf_cov.symm
    have hrem_le_rInf : rem * rInf = rem := by
      rw [sub_mul, hrInf_proj.isIdempotentElem.eq, hE_le]
    have hf_le_rInf : f * rInf = f := by rw [← hf_le_rem, mul_assoc, hrem_le_rInf]
    have hrem_E : rem * E = 0 := by
      rw [sub_mul, proj_mul_eq_right hE_proj hrInf_proj hE_le,
        hE_proj.isIdempotentElem.eq, sub_self]
    have hf_orth : ∀ e ∈ Sinf, f * e = 0 := fun e he ↦ by
      have he_le_E : e * E = e :=
        projLe_projSup (p := fun x : Sinf ↦ x.1) (fun x ↦ (hSinf_P.1 x.1 x.2).1.2.1) ⟨e, he⟩
      have he_left : E * e = e := proj_mul_eq_right (hSinf_P.1 e he).1.2.1 hE_proj he_le_E
      calc f * e = (f * rem) * (E * e) := by rw [hf_le_rem, he_left]
        _ = f * (rem * E) * e := by simp only [mul_assoc]
        _ = 0 := by rw [hrem_E, mul_zero, zero_mul]
    have hf_not_mem : f ∉ Sinf := fun hfS ↦ by
      have h0 := hf_orth f hfS
      rw [hf_ab.2.1.isIdempotentElem.eq] at h0
      exact hf_ne h0
    have hSf_P : insert f Sinf ∈ P_inf := by
      refine ⟨?_, ?_⟩
      · rintro e (rfl | he)
        · exact ⟨hf_ab, hf_ne, hf_le_rInf⟩
        · exact hSinf_P.1 e he
      · rintro e₁ (rfl | he₁) e₂ (rfl | he₂) hne'
        · exact absurd rfl hne'
        · exact hf_orth e₂ he₂
        · exact proj_orth_symm hf_ab.2.1 (hSinf_P.1 e₁ he₁).1.2.1 (hf_orth e₁ he₁)
        · exact hSinf_P.2 e₁ he₁ e₂ he₂ hne'
    exact hf_not_mem (hSinf_max hSf_P (Set.subset_insert f Sinf) (Set.mem_insert f Sinf))
  have hSinf_count : Countable Sinf :=
    countable_of_orth_nonzero_proj (fun e ↦ (hSinf_P.1 e.1 e.2).1.2.1)
      (fun e ↦ (hSinf_P.1 e.1 e.2).2.1) hSinf_orth
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat Sinf
  let dSeq : ℕ → (H →L[ℂ] H) := fun m ↦
    if h : ∃ e : Sinf, enum e = m then h.choose.1 else 0
  have hdSeq_ab : ∀ m, IsAbelianProj M (dSeq m) := fun m ↦ by
    dsimp only [dSeq]
    split_ifs with h
    · exact (hSinf_P.1 h.choose.1 h.choose.2).1
    · exact isAbelianProj_zero M
  have hdSeq_le_rInf : ∀ m, dSeq m * rInf = dSeq m := fun m ↦ by
    dsimp only [dSeq]
    split_ifs with h
    · exact (hSinf_P.1 h.choose.1 h.choose.2).2.2
    · exact zero_mul _
  have hdSeq_orth : Pairwise fun m₁ m₂ ↦ dSeq m₁ * dSeq m₂ = 0 := fun m₁ m₂ hne ↦ by
    dsimp only [dSeq]
    split_ifs with h₁ h₂
    · exact hSinf_orth fun heq ↦
        hne (h₁.choose_spec.symm.trans ((congrArg enum heq).trans h₂.choose_spec))
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  have hdSeq_sup : projSup dSeq = rInf := by
    have h1 : projSup dSeq * rInf = projSup dSeq :=
      projSup_le (fun m ↦ (hdSeq_ab m).2.1) hrInf_proj hdSeq_le_rInf
    have h2 : rInf * projSup dSeq = rInf := by
      rw [← hSinf_sup]
      refine projSup_le (fun e ↦ (hSinf_P.1 e.1 e.2).1.2.1) (isStarProjection_projSup dSeq)
        fun e ↦ ?_
      have heq : dSeq (enum e) = e.1 := by
        have hex : ∃ e' : Sinf, enum e' = enum e := ⟨e, rfl⟩
        simp only [dSeq, hex, ↓reduceDIte]
        exact congrArg Subtype.val (henum_inj hex.choose_spec)
      rw [← heq]
      exact projLe_projSup (fun m ↦ (hdSeq_ab m).2.1) (enum e)
    exact h1.symm.trans (proj_mul_eq_right hrInf_proj (isStarProjection_projSup dSeq) h2)
  have hw₁_ex : ∀ k : ℕ, ∃ v : H →L[ℂ] H, v ∈ M ∧ star v * v = b k ∧ v * star v = b (2 * k) :=
    fun k ↦ abelian_equiv_of_centralCover_eq (hb_ab k) (hb_ab (2 * k))
      ((hb_cov k).trans (hb_cov (2 * k)).symm)
  choose w₁ hw₁_mem hw₁_init hw₁_fin using hw₁_ex
  have hw₂_ex : ∀ m : ℕ, ∃ v : H →L[ℂ] H, v ∈ M ∧ star v * v = dSeq m ∧
      v * star v = centralCover M (dSeq m) * b (2 * m + 1) := fun m ↦ by
    have hd_le_z : dSeq m * zInf = dSeq m := by
      rw [← hdSeq_le_rInf m, mul_assoc, hrInf_le_z]
    have hd_cov_le : centralCover M (dSeq m) * zInf = centralCover M (dSeq m) :=
      centralCover_le (hdSeq_ab m).1 hz_mem hz_proj hd_le_z
    refine abelian_equiv_of_centralCover_eq (hdSeq_ab m)
      (isAbelianProj_mul_central (hb_ab (2 * m + 1)) (centralCover_mem_center (hdSeq_ab m).1)
        (isStarProjection_centralCover M (dSeq m))) ?_
    rw [centralCover_mul_central (hb_ab (2 * m + 1)).1 (hb_ab (2 * m + 1)).2.1
      (centralCover_mem_center (hdSeq_ab m).1) (isStarProjection_centralCover M (dSeq m)),
      hb_cov (2 * m + 1), hd_cov_le]
  choose w₂ hw₂_mem hw₂_init hw₂_fin using hw₂_ex
  let wSum : ℕ ⊕ ℕ → (H →L[ℂ] H) := Sum.elim w₁ w₂
  let eSum : ℕ ⊕ ℕ → (H →L[ℂ] H) := Sum.elim b dSeq
  let fSum : ℕ ⊕ ℕ → (H →L[ℂ] H) :=
    Sum.elim (fun k ↦ b (2 * k)) (fun m ↦ centralCover M (dSeq m) * b (2 * m + 1))
  have hfSum_proj : ∀ idx, IsStarProjection (fSum idx) := fun idx ↦ by
    cases idx with
    | inl k => exact (hb_ab (2 * k)).2.1
    | inr m =>
      exact (isAbelianProj_mul_central (hb_ab (2 * m + 1)) (centralCover_mem_center (hdSeq_ab m).1)
        (isStarProjection_centralCover M (dSeq m))).2.1
  have hb_dSeq_orth : ∀ k m, b k * dSeq m = 0 := fun k m ↦ by
    have hbk_B : b k * B = b k := projLe_projSup (fun n ↦ (hb_ab n).2.1) k
    have hB_rInf : B * rInf = 0 := by
      rw [mul_sub, hB_le_z, hB_proj.isIdempotentElem.eq, sub_self]
    have hrInf_d : rInf * dSeq m = dSeq m :=
      proj_mul_eq_right (hdSeq_ab m).2.1 hrInf_proj (hdSeq_le_rInf m)
    calc b k * dSeq m = (b k * B) * (rInf * dSeq m) := by rw [hbk_B, hrInf_d]
      _ = b k * (B * rInf) * dSeq m := by simp only [mul_assoc]
      _ = 0 := by rw [hB_rInf, mul_zero, zero_mul]
  have heSum_orth : Pairwise fun i j ↦ eSum i * eSum j = 0 := by
    intro i j hne
    cases i with
    | inl k₁ =>
      cases j with
      | inl k₂ => exact hb_orth fun h ↦ hne (congrArg Sum.inl h)
      | inr m₂ => exact hb_dSeq_orth k₁ m₂
    | inr m₁ =>
      cases j with
      | inl k₂ => exact proj_orth_symm (hb_ab k₂).2.1 (hdSeq_ab m₁).2.1 (hb_dSeq_orth k₂ m₁)
      | inr m₂ => exact hdSeq_orth fun h ↦ hne (congrArg Sum.inr h)
  have hfSum_orth : Pairwise fun i j ↦ fSum i * fSum j = 0 := by
    intro i j hne
    cases i with
    | inl k₁ =>
      cases j with
      | inl k₂ => exact hb_orth fun h ↦ hne (congrArg Sum.inl (by omega))
      | inr m₂ =>
        change b (2 * k₁) * (centralCover M (dSeq m₂) * b (2 * m₂ + 1)) = 0
        rw [← mul_assoc, ← M.mul_comm_of_mem_center (centralCover_mem_center (hdSeq_ab m₂).1)
          (hb_ab (2 * k₁)).1, mul_assoc, hb_orth (by omega), mul_zero]
    | inr m₁ =>
      cases j with
      | inl k₂ =>
        change (centralCover M (dSeq m₁) * b (2 * m₁ + 1)) * b (2 * k₂) = 0
        rw [mul_assoc, hb_orth (by omega), mul_zero]
      | inr m₂ =>
        change (centralCover M (dSeq m₁) * b (2 * m₁ + 1)) *
          (centralCover M (dSeq m₂) * b (2 * m₂ + 1)) = 0
        have hne' : m₁ ≠ m₂ := fun h ↦ hne (congrArg Sum.inr h)
        calc (centralCover M (dSeq m₁) * b (2 * m₁ + 1)) *
              (centralCover M (dSeq m₂) * b (2 * m₂ + 1))
            = (centralCover M (dSeq m₁) * centralCover M (dSeq m₂)) *
                (b (2 * m₁ + 1) * b (2 * m₂ + 1)) := by
              rw [mul_assoc (centralCover M (dSeq m₁)), ← mul_assoc (b (2 * m₁ + 1)),
                ← M.mul_comm_of_mem_center (centralCover_mem_center (hdSeq_ab m₂).1)
                  (hb_ab (2 * m₁ + 1)).1, mul_assoc, mul_assoc]
          _ = 0 := by rw [hb_orth (by omega), mul_zero]
  obtain ⟨w, hw_mem, hw_init, hw_fin, _⟩ := exists_partialIsometry_sum wSum eSum fSum
    (fun idx ↦ by cases idx <;> [exact hw₁_mem _; exact hw₂_mem _])
    (fun idx ↦ by cases idx <;> [exact (hb_ab _).2.1; exact (hdSeq_ab _).2.1])
    hfSum_proj
    (fun idx ↦ by cases idx <;> [exact hw₁_init _; exact hw₂_init _])
    (fun idx ↦ by cases idx <;> [exact hw₁_fin _; exact hw₂_fin _])
    heSum_orth hfSum_orth
  have hw_init_eq : star w * w = zInf := by
    rw [hw_init, projSup_sum_elim_of_orth (fun k ↦ (hb_ab k).2.1) (fun m ↦ (hdSeq_ab m).2.1)
      hb_orth hdSeq_orth hb_dSeq_orth, hdSeq_sup]
    exact add_sub_cancel B zInf
  have hw_fin_le_B : (w * star w) * B = w * star w := by
    rw [hw_fin]
    refine projSup_le hfSum_proj hB_proj fun idx ↦ ?_
    cases idx with
    | inl k => exact projLe_projSup (fun n ↦ (hb_ab n).2.1) (2 * k)
    | inr m =>
      change (centralCover M (dSeq m) * b (2 * m + 1)) * B =
        centralCover M (dSeq m) * b (2 * m + 1)
      rw [mul_assoc, projLe_projSup (fun n ↦ (hb_ab n).2.1) (2 * m + 1)]
  obtain ⟨U, hU_mem, hU_init, hU_fin⟩ := cantor_schroder_bernstein (M.center_le hz_mem)
    hB_mem hw_mem hz_proj hB_proj hB_le_z hw_init_eq hw_fin_le_B
  let pInf : ℕ → (H →L[ℂ] H) := fun k ↦ star U * b k * U
  have hpInf_v : ∀ k, star (b k * U) * (b k * U) = pInf k ∧ (b k * U) * star (b k * U) = b k := by
    intro k
    have hbk_B : b k * B = b k := projLe_projSup (fun n ↦ (hb_ab n).2.1) k
    refine ⟨?_, ?_⟩
    · calc star (b k * U) * (b k * U) = star U * (star (b k) * b k) * U := by
            rw [star_mul]; simp only [mul_assoc]
        _ = star U * b k * U := by
            rw [(hb_ab k).2.1.isSelfAdjoint.star_eq, (hb_ab k).2.1.isIdempotentElem.eq]
    · calc (b k * U) * star (b k * U) = b k * (U * star U) * star (b k) := by
            rw [star_mul]; simp only [mul_assoc]
        _ = (b k * B) * b k := by rw [hU_fin, (hb_ab k).2.1.isSelfAdjoint.star_eq]
        _ = b k := by rw [hbk_B, (hb_ab k).2.1.isIdempotentElem.eq]
  have hpInf_proj : ∀ k, IsStarProjection (pInf k) := fun k ↦ by
    rw [isStarProjection_iff_clm]
    have h1 : (b k * U) * (star U * b k) = b k := by
      have h := (hpInf_v k).2
      rwa [star_mul, (hb_ab k).2.1.isSelfAdjoint.star_eq] at h
    refine ⟨?_, ?_⟩
    · calc (star U * b k * U) * (star U * b k * U)
          = star U * ((b k * U) * (star U * b k)) * U := by simp only [mul_assoc]
        _ = star U * b k * U := by rw [h1]
    · simp only [pInf, star_mul, star_star, (hb_ab k).2.1.isSelfAdjoint.star_eq, mul_assoc]
  refine ⟨pInf, fun k ↦ ?_, fun i j hij ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact isAbelianProj_of_murrayVonNeumannEquiv (star_mem (mul_mem (hb_ab k).1 hU_mem)) (hb_ab k)
      (hpInf_proj k) (by rw [star_star]; exact (hpInf_v k).2)
      (by rw [star_star]; exact (hpInf_v k).1)
  · have hbi_B : b i * B = b i := projLe_projSup (fun n ↦ (hb_ab n).2.1) i
    calc (star U * b i * U) * (star U * b j * U)
        = star U * ((b i * (U * star U)) * b j) * U := by simp only [mul_assoc]
      _ = star U * (b i * b j) * U := by rw [hU_fin, hbi_B]
      _ = 0 := by rw [hb_orth hij, mul_zero, zero_mul]
  · exact (centralCover_eq_of_murrayVonNeumannEquiv (mul_mem (hb_ab k).1 hU_mem) (hpInf_proj k)
      (hb_ab k).2.1 (hpInf_v k).1 (hpInf_v k).2).trans (hb_cov k)
  · ext x
    have h1 : HasSum (fun k ↦ pInf k x) (projSup pInf x) :=
      (hasSum_projSup_of_orth hpInf_proj (fun i j hij ↦ by
        have hbi_B : b i * B = b i := projLe_projSup (fun n ↦ (hb_ab n).2.1) i
        calc (star U * b i * U) * (star U * b j * U)
            = star U * ((b i * (U * star U)) * b j) * U := by simp only [mul_assoc]
          _ = star U * (b i * b j) * U := by rw [hU_fin, hbi_B]
          _ = 0 := by rw [hb_orth hij, mul_zero, zero_mul]) x).1
    have h2 : HasSum (fun k ↦ b k (U x)) (B (U x)) :=
      (hasSum_projSup_of_orth (fun k ↦ (hb_ab k).2.1) hb_orth (U x)).1
    have h3 : HasSum (fun k ↦ pInf k x) ((star U * B * U) x) := by
      simpa only [Function.comp_def, pInf, mul_apply_eq_comp'] using
        h2.map (star U) (star U).continuous
    have hBU : star U * B * U = zInf := by
      have hU_B : B * U = U := final_mul_partialIsometry hB_proj hU_fin
      rw [mul_assoc, hU_B, hU_init]
    rw [hBU] at h3
    exact h1.unique h3

/-- **Existence of Central Type I Decomposition**: every Type I von Neumann algebra on a separable
complex Hilbert space admits a central decomposition into Type $\mathrm{I}_d$ homogeneous
components ($d \in \mathbb{N}_{\ge 1} \cup \{\infty\}$). -/
theorem exists_typeIDecomp [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) (hI : M.IsTypeI) : Nonempty (TypeIDecomp M) := by
  classical
  obtain ⟨r, a, hr_props, ha_ab, ha_cov, hr_zero, hr_mono, ha_orth, hsum_r⟩ :=
    exists_greedy_abelian_seq hI
  have hr_mem : ∀ k, r k ∈ M := fun k ↦ (hr_props k).1
  have hr_proj : ∀ k, IsStarProjection (r k) := fun k ↦ (hr_props k).2
  let c : ℕ → (H →L[ℂ] H) := fun k ↦ centralCover M (r k)
  have hc_mem : ∀ k, c k ∈ M.center := fun k ↦ centralCover_mem_center (hr_mem k)
  have hc_proj : ∀ k, IsStarProjection (c k) := fun k ↦ isStarProjection_centralCover M (r k)
  have hc_zero : c 0 = 1 := by
    change centralCover M (r 0) = 1
    rw [hr_zero]
    exact centralCover_of_central (one_mem _) isStarProjection_one_clm
  have hc_mono : ∀ {i j}, i ≤ j → c j * c i = c j := fun {i j} hij ↦
    centralCover_mono (hr_mem j) (hr_mem i) (hr_proj i) (hr_mono hij)
  let cSup : H →L[ℂ] H := projSup fun k ↦ 1 - c k
  have hcSup_mem : cSup ∈ M.center :=
    projSup_mem_center fun k ↦ sub_mem (one_mem _) (hc_mem k)
  have hcSup_proj : IsStarProjection cSup := isStarProjection_projSup _
  let z : Option ℕ → (H →L[ℂ] H)
    | some n => c n - c (n + 1)
    | none => 1 - cSup
  have hz_mem : ∀ d, z d ∈ M.center := fun d ↦ by
    cases d with
    | some n => exact sub_mem (hc_mem n) (hc_mem (n + 1))
    | none => exact sub_mem (one_mem _) hcSup_mem
  have hz_proj : ∀ d, IsStarProjection (z d) := fun d ↦ by
    cases d with
    | some n =>
      exact isStarProjection_sub_of_le (hc_proj (n + 1)) (hc_proj n) (hc_mono (Nat.le_succ n))
    | none => exact isStarProjection_one_sub hcSup_proj
  have hz_none_mul_c : ∀ k, z none * c k = z none := fun k ↦ by
    have hle : (1 - c k) * cSup = 1 - c k :=
      projLe_projSup (p := fun m ↦ 1 - c m) (fun m ↦ isStarProjection_one_sub (hc_proj m)) k
    have h0 : z none * (1 - c k) = 0 := by
      have h1 : cSup * (1 - c k) = 1 - c k :=
        proj_mul_eq_right (isStarProjection_one_sub (hc_proj k)) hcSup_proj hle
      change (1 - cSup) * (1 - c k) = 0
      rw [sub_mul, one_mul, h1, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have hz_orth : Pairwise fun d₁ d₂ ↦ z d₁ * z d₂ = 0 := by
    have hlt_nat : ∀ {n m : ℕ}, n < m → z (some n) * z (some m) = 0 := fun {n m} hnm ↦ by
      have h1 : z (some n) * c (n + 1) = 0 := by
        change (c n - c (n + 1)) * c (n + 1) = 0
        rw [sub_mul, proj_mul_eq_right (hc_proj (n + 1)) (hc_proj n) (hc_mono (Nat.le_succ n)),
          (hc_proj (n + 1)).isIdempotentElem.eq, sub_self]
      have h2 : c (n + 1) * z (some m) = z (some m) := by
        change c (n + 1) * (c m - c (m + 1)) = c m - c (m + 1)
        rw [mul_sub,
          proj_mul_eq_right (hc_proj m) (hc_proj (n + 1)) (hc_mono hnm),
          proj_mul_eq_right (hc_proj (m + 1)) (hc_proj (n + 1)) (hc_mono (Nat.le_succ_of_le hnm))]
      calc z (some n) * z (some m) = z (some n) * (c (n + 1) * z (some m)) := by rw [h2]
        _ = (z (some n) * c (n + 1)) * z (some m) := by rw [← mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    have hfin_inf : ∀ n : ℕ, z (some n) * z none = 0 := fun n ↦ by
      have h1 : z (some n) * c (n + 1) = 0 := by
        change (c n - c (n + 1)) * c (n + 1) = 0
        rw [sub_mul, proj_mul_eq_right (hc_proj (n + 1)) (hc_proj n) (hc_mono (Nat.le_succ n)),
          (hc_proj (n + 1)).isIdempotentElem.eq, sub_self]
      have h2 : c (n + 1) * z none = z none :=
        proj_mul_eq_right (hz_proj none) (hc_proj (n + 1)) (hz_none_mul_c (n + 1))
      calc z (some n) * z none = z (some n) * (c (n + 1) * z none) := by rw [h2]
        _ = (z (some n) * c (n + 1)) * z none := by rw [← mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    intro d₁ d₂ hne
    cases d₁ with
    | none =>
      cases d₂ with
      | none => exact absurd rfl hne
      | some n => exact proj_orth_symm (hz_proj (some n)) (hz_proj none) (hfin_inf n)
    | some n =>
      cases d₂ with
      | none => exact hfin_inf n
      | some m =>
        rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg some h)) with h | h
        · exact hlt_nat h
        · exact proj_orth_symm (hz_proj (some m)) (hz_proj (some n)) (hlt_nat h)
  have hz_sup : projSup z = 1 := by
    have h1_c_le : ∀ n, (1 - c n) * projSup z = 1 - c n := by
      intro n
      induction n with
      | zero => rw [hc_zero, sub_self, zero_mul]
      | succ n ih =>
        have hsplit : 1 - c (n + 1) = (1 - c n) + z (some n) := by
          change 1 - c (n + 1) = (1 - c n) + (c n - c (n + 1)); abel
        rw [hsplit, add_mul, ih, projLe_projSup hz_proj (some n)]
    have hcSup_le : cSup * projSup z = cSup :=
      projSup_le (fun k ↦ isStarProjection_one_sub (hc_proj k)) (isStarProjection_projSup z) h1_c_le
    have hnone_le : z none * projSup z = z none := projLe_projSup hz_proj none
    have h1 : (cSup + z none) * projSup z = cSup + z none := by
      rw [add_mul, hcSup_le, hnone_le]
    have h2 : cSup + z none = 1 := add_sub_cancel cSup 1
    rwa [h2, one_mul] at h1
  let b : ℕ → (H →L[ℂ] H) := fun k ↦ z none * a k
  have hb_ab : ∀ k, IsAbelianProj M (b k) := fun k ↦
    isAbelianProj_mul_central (ha_ab k) (hz_mem none) (hz_proj none)
  have hb_orth : Pairwise fun i j ↦ b i * b j = 0 := fun i j hij ↦ by
    calc (z none * a i) * (z none * a j)
        = (z none * z none) * (a i * a j) := by
          rw [mul_assoc (z none) (a i), ← mul_assoc (a i) (z none),
            ← M.mul_comm_of_mem_center (hz_mem none) (ha_ab i).1, mul_assoc, mul_assoc]
      _ = 0 := by rw [ha_orth hij, mul_zero]
  have hb_cov : ∀ k, centralCover M (b k) = z none := fun k ↦ by
    rw [centralCover_mul_central (ha_ab k).1 (ha_ab k).2.1 (hz_mem none) (hz_proj none),
      ha_cov k, hz_none_mul_c k]
  obtain ⟨pInf, hpInf_ab, hpInf_orth, hpInf_cov, hpInf_sup⟩ :=
    exists_infinite_abelian_decomp hI (hz_mem none) (hz_proj none) b hb_ab hb_orth hb_cov
  let p : ∀ d : Option ℕ, DimIdx d → (H →L[ℂ] H) := fun d ↦
    match d with
    | some n => fun j ↦ z (some n) * a j.val
    | none => pInf
  have hp_ab : ∀ d j, IsAbelianProj M (p d j) := fun d ↦ by
    cases d with
    | some n =>
      intro j; exact isAbelianProj_mul_central (ha_ab j.val) (hz_mem (some n)) (hz_proj (some n))
    | none => exact hpInf_ab
  have hp_orth : ∀ d, Pairwise fun i j ↦ p d i * p d j = 0 := fun d ↦ by
    cases d with
    | some n =>
      intro i j hij
      have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      calc (z (some n) * a i.val) * (z (some n) * a j.val)
          = (z (some n) * z (some n)) * (a i.val * a j.val) := by
            rw [mul_assoc (z (some n)) (a i.val), ← mul_assoc (a i.val) (z (some n)),
              ← M.mul_comm_of_mem_center (hz_mem (some n)) (ha_ab i.val).1, mul_assoc, mul_assoc]
        _ = 0 := by rw [ha_orth hval, mul_zero]
    | none => exact hpInf_orth
  have hp_cov : ∀ d j, centralCover M (p d j) = z d := fun d ↦ by
    cases d with
    | some n =>
      intro (j : Fin (n + 1))
      change centralCover M (z (some n) * a j.val) = c n - c (n + 1)
      rw [centralCover_mul_central (ha_ab j.val).1 (ha_ab j.val).2.1 (hz_mem (some n))
        (hz_proj (some n)), ha_cov j.val]
      change (c n - c (n + 1)) * c j.val = c n - c (n + 1)
      rw [sub_mul, hc_mono (Nat.le_of_lt_succ j.isLt), hc_mono (Nat.le_of_lt j.isLt)]
    | none => exact hpInf_cov
  have hp_sup : ∀ d, projSup (p d) = z d := fun d ↦ by
    cases d with
    | some n =>
      change projSup (fun j : Fin (n + 1) ↦ z (some n) * a j.val) = z (some n)
      rw [projSup_fintype_of_orth (p := fun j : Fin (n + 1) ↦ z (some n) * a j.val)
        (fun j : Fin (n + 1) ↦ (hp_ab (some n) j).2.1)
        (fun i j hij ↦ hp_orth (some n) hij)]
      have hzr : z (some n) * r (n + 1) = 0 := by
        have h1 : z (some n) * c (n + 1) = 0 := by
          change (c n - c (n + 1)) * c (n + 1) = 0
          rw [sub_mul, proj_mul_eq_right (hc_proj (n + 1)) (hc_proj n) (hc_mono (Nat.le_succ n)),
            (hc_proj (n + 1)).isIdempotentElem.eq, sub_self]
        have h2 : c (n + 1) * r (n + 1) = r (n + 1) :=
          proj_mul_eq_right (hr_proj (n + 1)) (hc_proj (n + 1))
            (projLe_centralCover (hr_proj (n + 1)))
        calc z (some n) * r (n + 1) = z (some n) * (c (n + 1) * r (n + 1)) := by rw [h2]
          _ = (z (some n) * c (n + 1)) * r (n + 1) := by rw [← mul_assoc]
          _ = 0 := by rw [h1, zero_mul]
      have hsum_fin : (∑ j : Fin (n + 1), a j.val) + r (n + 1) = 1 := by
        rw [Fin.sum_univ_eq_sum_range]; exact hsum_r (n + 1)
      calc (∑ j : Fin (n + 1), z (some n) * a j.val)
          = z (some n) * (∑ j : Fin (n + 1), a j.val) + z (some n) * r (n + 1) := by
            rw [Finset.mul_sum, hzr, add_zero]
        _ = z (some n) * ((∑ j : Fin (n + 1), a j.val) + r (n + 1)) := by rw [← mul_add]
        _ = z (some n) := by rw [hsum_fin, mul_one]
    | none => exact hpInf_sup
  have hu_ex : ∀ (d : Option ℕ) (j : DimIdx d),
      ∃ v : H →L[ℂ] H, v ∈ M ∧ star v * v = p d (dimIdxZero d) ∧ v * star v = p d j ∧
        (j = dimIdxZero d → v = p d (dimIdxZero d)) := fun d j ↦ by
    by_cases h0 : j = dimIdxZero d
    · subst h0
      exact ⟨p d (dimIdxZero d), (hp_ab d _).1,
        by rw [(hp_ab d _).2.1.isSelfAdjoint.star_eq, (hp_ab d _).2.1.isIdempotentElem.eq],
        by rw [(hp_ab d _).2.1.isSelfAdjoint.star_eq, (hp_ab d _).2.1.isIdempotentElem.eq],
        fun _ ↦ rfl⟩
    · obtain ⟨v, hv_mem, hv_init, hv_fin⟩ := abelian_equiv_of_centralCover_eq
        (hp_ab d (dimIdxZero d)) (hp_ab d j) ((hp_cov d _).trans (hp_cov d j).symm)
      exact ⟨v, hv_mem, hv_init, hv_fin, fun h ↦ absurd h h0⟩
  choose u hu_mem hu_init hu_fin hu_zero using hu_ex
  exact ⟨{
    z := z
    p := p
    u := u
    z_mem_center := hz_mem
    z_proj := hz_proj
    z_orth := hz_orth
    z_sup := hz_sup
    p_abelian := hp_ab
    p_orth := hp_orth
    p_sup := hp_sup
    p_centralCover := hp_cov
    u_mem := hu_mem
    u_init := hu_init
    u_fin := hu_fin
    u_zero := fun d ↦ hu_zero d (dimIdxZero d) rfl
  }⟩

/-! ### Basic Identities, Central Lift, and Matrix Coordinates -/

namespace TypeIDecomp

variable {M : VonNeumannAlgebra H} (D : TypeIDecomp M)

lemma p_mem (d : Option ℕ) (j : DimIdx d) : D.p d j ∈ M := (D.p_abelian d j).1

lemma p_proj (d : Option ℕ) (j : DimIdx d) : IsStarProjection (D.p d j) := (D.p_abelian d j).2.1

lemma p_le_z (d : Option ℕ) (j : DimIdx d) : D.p d j * D.z d = D.p d j := by
  rw [← D.p_sup d]
  exact projLe_projSup (fun i ↦ D.p_proj d i) j

lemma z_mul_p (d : Option ℕ) (j : DimIdx d) : D.z d * D.p d j = D.p d j :=
  proj_mul_eq_right (D.p_proj d j) (D.z_proj d) (D.p_le_z d j)

lemma u_mul_p0 (d : Option ℕ) (j : DimIdx d) : D.u d j * D.p d (dimIdxZero d) = D.u d j :=
  partialIsometry_mul_init (D.p_proj d (dimIdxZero d)) (D.u_init d j)

lemma p_mul_u (d : Option ℕ) (j : DimIdx d) : D.p d j * D.u d j = D.u d j :=
  final_mul_partialIsometry (D.p_proj d j) (D.u_fin d j)

lemma p0_mul_star_u (d : Option ℕ) (j : DimIdx d) :
    D.p d (dimIdxZero d) * star (D.u d j) = star (D.u d j) := by
  have h := congrArg star (D.u_mul_p0 d j)
  rwa [star_mul, (D.p_proj d (dimIdxZero d)).isSelfAdjoint.star_eq] at h

lemma star_u_mul_p (d : Option ℕ) (j : DimIdx d) :
    star (D.u d j) * D.p d j = star (D.u d j) := by
  have h := congrArg star (D.p_mul_u d j)
  rwa [star_mul, (D.p_proj d j).isSelfAdjoint.star_eq] at h

lemma star_u_mul_u (d : Option ℕ) (i j : DimIdx d) :
    star (D.u d i) * D.u d j = if i = j then D.p d (dimIdxZero d) else 0 := by
  split_ifs with h
  · subst h; exact D.u_init d i
  · calc star (D.u d i) * D.u d j = (star (D.u d i) * D.p d i) * (D.p d j * D.u d j) := by
          rw [D.star_u_mul_p d i, D.p_mul_u d j]
      _ = star (D.u d i) * (D.p d i * D.p d j) * D.u d j := by simp only [mul_assoc]
      _ = 0 := by rw [D.p_orth d h, mul_zero, zero_mul]

lemma z_mul_u (d : Option ℕ) (j : DimIdx d) : D.z d * D.u d j = D.u d j := by
  rw [← D.p_mul_u d j, ← mul_assoc, D.z_mul_p d j]

lemma u_mul_z (d : Option ℕ) (j : DimIdx d) : D.u d j * D.z d = D.u d j := by
  rw [← M.mul_comm_of_mem_center (D.z_mem_center d) (D.u_mem d j), D.z_mul_u d j]

lemma norm_u_apply (d : Option ℕ) (j : DimIdx d) (x : H) :
    ‖D.u d j x‖ = ‖D.p d (dimIdxZero d) x‖ :=
  norm_partialIsometry_apply (D.u_init d j) (D.p_proj d (dimIdxZero d)) x

lemma norm_star_u_apply (d : Option ℕ) (j : DimIdx d) (x : H) :
    ‖star (D.u d j) x‖ = ‖D.p d j x‖ := by
  refine norm_partialIsometry_apply ?_ (D.p_proj d j) x
  rw [star_star]; exact D.u_fin d j

lemma norm_u_le_one (d : Option ℕ) (j : DimIdx d) : ‖D.u d j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, D.norm_u_apply d j x]
  exact norm_proj_apply_le (D.p_proj d (dimIdxZero d)) x

lemma norm_star_u_le_one (d : Option ℕ) (j : DimIdx d) : ‖star (D.u d j)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, D.norm_star_u_apply d j x]
  exact norm_proj_apply_le (D.p_proj d j) x

lemma summable_centralLift_terms (d : Option ℕ) (a : H →L[ℂ] H) (x : H) :
    Summable (fun i : DimIdx d ↦ (D.u d i * a * star (D.u d i)) x) ∧
      ‖∑' i : DimIdx d, (D.u d i * a * star (D.u d i)) x‖ ≤ ‖a‖ * ‖x‖ := by
  have horth : ∀ i j : DimIdx d, i ≠ j →
      ⟪(D.u d i * a * star (D.u d i)) x, (D.u d j * a * star (D.u d j)) x⟫_ℂ = 0 := by
    intro i j hij
    have h1 : D.p d i * (D.u d i * a * star (D.u d i)) = D.u d i * a * star (D.u d i) := by
      simp only [← mul_assoc, D.p_mul_u d i]
    have h2 : D.p d j * (D.u d j * a * star (D.u d j)) = D.u d j * a * star (D.u d j) := by
      simp only [← mul_assoc, D.p_mul_u d j]
    rw [← congrArg (fun T : H →L[ℂ] H ↦ T x) h1, ← congrArg (fun T : H →L[ℂ] H ↦ T x) h2]
    change ⟪D.p d i ((D.u d i * a * star (D.u d i)) x),
      D.p d j ((D.u d j * a * star (D.u d j)) x)⟫_ℂ = 0
    rw [← inner_star_apply, (D.p_proj d i).isSelfAdjoint.star_eq, ← mul_apply_eq_comp',
      D.p_orth d hij, zero_apply, inner_zero_right]
  have hbound : ∀ s : Finset (DimIdx d),
      ∑ i ∈ s, ‖(D.u d i * a * star (D.u d i)) x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := fun s ↦ by
    have hterm : ∀ i : DimIdx d, ‖(D.u d i * a * star (D.u d i)) x‖ ^ 2 ≤
        ‖a‖ ^ 2 * ‖D.p d i x‖ ^ 2 := fun i ↦ by
      have h1 : ‖(D.u d i * a * star (D.u d i)) x‖ ≤ ‖a‖ * ‖D.p d i x‖ := by
        change ‖D.u d i (a (star (D.u d i) x))‖ ≤ ‖a‖ * ‖D.p d i x‖
        calc ‖D.u d i (a (star (D.u d i) x))‖
            = ‖D.p d (dimIdxZero d) (a (star (D.u d i) x))‖ := D.norm_u_apply d i _
          _ ≤ ‖a (star (D.u d i) x)‖ := norm_proj_apply_le (D.p_proj d (dimIdxZero d)) _
          _ ≤ ‖a‖ * ‖star (D.u d i) x‖ := a.le_opNorm _
          _ = ‖a‖ * ‖D.p d i x‖ := by rw [D.norm_star_u_apply d i x]
      calc ‖(D.u d i * a * star (D.u d i)) x‖ ^ 2
          ≤ (‖a‖ * ‖D.p d i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖a‖ ^ 2 * ‖D.p d i x‖ ^ 2 := mul_pow _ _ 2
    have hsum_p := (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) x).2
    rw [D.p_sup d] at hsum_p
    have hfin_le : ∑ i ∈ s, ‖D.p d i x‖ ^ 2 ≤ ‖D.z d x‖ ^ 2 :=
      sum_le_hasSum s (fun i _ ↦ sq_nonneg _) hsum_p
    have hz_le : ‖D.z d x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_proj_apply_le (D.z_proj d) x) 2
    calc ∑ i ∈ s, ‖(D.u d i * a * star (D.u d i)) x‖ ^ 2
        ≤ ∑ i ∈ s, ‖a‖ ^ 2 * ‖D.p d i x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ‖a‖ ^ 2 * ∑ i ∈ s, ‖D.p d i x‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hfin_le.trans hz_le) (sq_nonneg _)
      _ = (‖a‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
  obtain ⟨hsum, hpyth⟩ := summable_of_orth_of_sum_norm_sq_le
    (fun i : DimIdx d ↦ (D.u d i * a * star (D.u d i)) x) horth hbound
  refine ⟨hsum, ?_⟩
  have hsq_le : ‖∑' i : DimIdx d, (D.u d i * a * star (D.u d i)) x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 :=
    le_of_tendsto hpyth (Eventually.of_forall hbound)
  nlinarith [norm_nonneg (∑' i : DimIdx d, (D.u d i * a * star (D.u d i)) x),
    mul_nonneg (norm_nonneg a) (norm_nonneg x)]

/-- Central lift of an operator $a$ from the abelian corner $p_{d,0} M p_{d,0}$ to the homogeneous
component $z_d M$: $\mathrm{centralLift}_d(a) = \sum_i u_{d,i} a u_{d,i}^*$ (strong sum). -/
noncomputable def centralLift (d : Option ℕ) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' i : DimIdx d, (D.u d i * a * star (D.u d i)) x
      map_add' := fun x y ↦ by
        simp only [map_add]
        exact ((D.summable_centralLift_terms d a x).1.hasSum.add
          (D.summable_centralLift_terms d a y).1.hasSum).tsum_eq
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact ((D.summable_centralLift_terms d a x).1.hasSum.const_smul c).tsum_eq }
    ‖a‖
    (fun x ↦ (D.summable_centralLift_terms d a x).2)

lemma hasSum_centralLift (d : Option ℕ) (a : H →L[ℂ] H) (x : H) :
    HasSum (fun i : DimIdx d ↦ (D.u d i * a * star (D.u d i)) x) (D.centralLift d a x) :=
  (D.summable_centralLift_terms d a x).1.hasSum

lemma norm_centralLift_le (d : Option ℕ) (a : H →L[ℂ] H) :
    ‖D.centralLift d a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

lemma p_mul_centralLift (d : Option ℕ) (a : H →L[ℂ] H) (i : DimIdx d) :
    D.p d i * D.centralLift d a = D.u d i * a * star (D.u d i) := by
  ext x
  have h1 : HasSum (fun j : DimIdx d ↦ D.p d i ((D.u d j * a * star (D.u d j)) x))
      (D.p d i (D.centralLift d a x)) := by
    simpa only [Function.comp_def] using
      (D.hasSum_centralLift d a x).map (D.p d i) (D.p d i).continuous
  have hfix : D.p d i ((D.u d i * a * star (D.u d i)) x) = (D.u d i * a * star (D.u d i)) x := by
    have h0 : D.p d i * (D.u d i * a * star (D.u d i)) = D.u d i * a * star (D.u d i) := by
      simp only [← mul_assoc, D.p_mul_u d i]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  have h2 : HasSum (fun j : DimIdx d ↦ D.p d i ((D.u d j * a * star (D.u d j)) x))
      ((D.u d i * a * star (D.u d i)) x) := by
    rw [← hfix]
    refine hasSum_single i fun j hji ↦ ?_
    have h0 : D.p d i * (D.u d j * a * star (D.u d j)) = 0 := by
      calc D.p d i * (D.u d j * a * star (D.u d j))
          = D.p d i * ((D.p d j * D.u d j) * a * star (D.u d j)) := by rw [D.p_mul_u d j]
        _ = (D.p d i * D.p d j) * (D.u d j * a * star (D.u d j)) := by simp only [mul_assoc]
        _ = 0 := by rw [D.p_orth d hji.symm, zero_mul]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  exact h1.unique h2

lemma centralLift_mul_p (d : Option ℕ) (a : H →L[ℂ] H) (j : DimIdx d) :
    D.centralLift d a * D.p d j = D.u d j * a * star (D.u d j) := by
  ext x
  have h1 := D.hasSum_centralLift d a (D.p d j x)
  have hfix : (D.u d j * a * star (D.u d j)) (D.p d j x) = (D.u d j * a * star (D.u d j)) x := by
    have h0 : (D.u d j * a * star (D.u d j)) * D.p d j = D.u d j * a * star (D.u d j) := by
      rw [mul_assoc, D.star_u_mul_p d j]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  have h2 : HasSum (fun i : DimIdx d ↦ (D.u d i * a * star (D.u d i)) (D.p d j x))
      ((D.u d j * a * star (D.u d j)) x) := by
    rw [← hfix]
    refine hasSum_single j fun i hij ↦ ?_
    have h0 : (D.u d i * a * star (D.u d i)) * D.p d j = 0 := by
      calc (D.u d i * a * star (D.u d i)) * D.p d j
          = (D.u d i * a * star (D.u d i)) * (D.p d i * D.p d j) := by
            rw [mul_assoc, mul_assoc (D.u d i * a), ← mul_assoc (star (D.u d i)),
              D.star_u_mul_p d i]
        _ = 0 := by rw [D.p_orth d hij, mul_zero]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  exact h1.unique h2

lemma centralLift_mul_z (d : Option ℕ) (a : H →L[ℂ] H) :
    D.centralLift d a * D.z d = D.centralLift d a := by
  ext x
  have h1 := D.hasSum_centralLift d a (D.z d x)
  have h2 := D.hasSum_centralLift d a x
  have hterm : ∀ i : DimIdx d, (D.u d i * a * star (D.u d i)) (D.z d x) =
      (D.u d i * a * star (D.u d i)) x := fun i ↦ by
    have h0 : star (D.u d i) * D.z d = star (D.u d i) := by
      have h := congrArg star (D.z_mul_u d i)
      rwa [star_mul, (D.z_proj d).isSelfAdjoint.star_eq] at h
    have h0' : (D.u d i * a * star (D.u d i)) * D.z d = D.u d i * a * star (D.u d i) := by
      rw [mul_assoc, h0]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0'
  simp_rw [hterm] at h1
  exact h1.unique h2

lemma z_mul_centralLift (d : Option ℕ) (a : H →L[ℂ] H) :
    D.z d * D.centralLift d a = D.centralLift d a := by
  ext x
  have h1 : HasSum (fun i : DimIdx d ↦ D.z d ((D.u d i * a * star (D.u d i)) x))
      (D.z d (D.centralLift d a x)) := by
    simpa only [Function.comp_def] using
      (D.hasSum_centralLift d a x).map (D.z d) (D.z d).continuous
  have h2 := D.hasSum_centralLift d a x
  have hterm : ∀ i : DimIdx d, D.z d ((D.u d i * a * star (D.u d i)) x) =
      (D.u d i * a * star (D.u d i)) x := fun i ↦ by
    have h0 : D.z d * (D.u d i * a * star (D.u d i)) = D.u d i * a * star (D.u d i) := by
      simp only [← mul_assoc, D.z_mul_u d i]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  simp_rw [hterm] at h1
  exact h1.unique h2

lemma centralLift_mul_p0 (d : Option ℕ) {a : H →L[ℂ] H}
    (ha : D.p d (dimIdxZero d) * a * D.p d (dimIdxZero d) = a) :
    D.centralLift d a * D.p d (dimIdxZero d) = a := by
  rw [D.centralLift_mul_p d a (dimIdxZero d), D.u_zero d,
    (D.p_proj d (dimIdxZero d)).isSelfAdjoint.star_eq, ha]

lemma centralLift_mem_center (d : Option ℕ) {a : H →L[ℂ] H} (ha_mem : a ∈ M)
    (ha_corner : D.p d (dimIdxZero d) * a * D.p d (dimIdxZero d) = a) :
    D.centralLift d a ∈ M.center := by
  have hL_mem : D.centralLift d a ∈ M := by
    have hcc : D.centralLift d a ∈ M.commutant.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro T hT
      ext x
      have h1 : HasSum (fun i : DimIdx d ↦ T ((D.u d i * a * star (D.u d i)) x))
          (T (D.centralLift d a x)) := by
        simpa only [Function.comp_def] using (D.hasSum_centralLift d a x).map T T.continuous
      have h2 := D.hasSum_centralLift d a (T x)
      have hterm : ∀ i : DimIdx d, T ((D.u d i * a * star (D.u d i)) x) =
          (D.u d i * a * star (D.u d i)) (T x) := fun i ↦ by
        have hmem : D.u d i * a * star (D.u d i) ∈ M :=
          mul_mem (mul_mem (D.u_mem d i) ha_mem) (star_mem (D.u_mem d i))
        exact congrArg (fun S : H →L[ℂ] H ↦ S x)
          ((VonNeumannAlgebra.mem_commutant_iff.mp hT) _ hmem).symm
      simp_rw [hterm] at h1
      exact h1.unique h2
    rwa [M.commutant_commutant] at hcc
  rw [VonNeumannAlgebra.mem_center_iff, VonNeumannAlgebra.mem_commutant_iff]
  refine ⟨hL_mem, fun y hy ↦ ?_⟩
  have hblock : ∀ i j : DimIdx d,
      D.p d i * (D.centralLift d a * y) * D.p d j =
        D.p d i * (y * D.centralLift d a) * D.p d j := fun i j ↦ by
    let b : H →L[ℂ] H := star (D.u d i) * y * D.u d j
    have hb_mem : b ∈ M := mul_mem (mul_mem (star_mem (D.u_mem d i)) hy) (D.u_mem d j)
    have hb_corner : D.p d (dimIdxZero d) * b * D.p d (dimIdxZero d) = b := by
      simp only [b, ← mul_assoc, D.p0_mul_star_u d i]
      simp only [mul_assoc, D.u_mul_p0 d j]
    have hab : a * b = b * a := by
      have hcomm := (D.p_abelian d (dimIdxZero d)).2.2 a ha_mem b hb_mem
      rwa [ha_corner, hb_corner] at hcomm
    calc D.p d i * (D.centralLift d a * y) * D.p d j
        = (D.p d i * D.centralLift d a) * y * (D.u d j * star (D.u d j)) := by
          rw [D.u_fin d j]; simp only [mul_assoc]
      _ = (D.u d i * a * star (D.u d i)) * y * (D.u d j * star (D.u d j)) := by
          rw [D.p_mul_centralLift d a i]
      _ = D.u d i * (a * b) * star (D.u d j) := by simp only [b, mul_assoc]
      _ = D.u d i * (b * a) * star (D.u d j) := by rw [hab]
      _ = (D.u d i * star (D.u d i)) * y * (D.u d j * a * star (D.u d j)) := by
          simp only [b, mul_assoc]
      _ = D.p d i * y * (D.centralLift d a * D.p d j) := by
          rw [D.u_fin d i, D.centralLift_mul_p d a j]
      _ = D.p d i * (y * D.centralLift d a) * D.p d j := by simp only [mul_assoc]
  have hcol : ∀ j : DimIdx d,
      (D.centralLift d a * y) * D.p d j = (y * D.centralLift d a) * D.p d j := fun j ↦ by
    ext x
    have hL : HasSum (fun i : DimIdx d ↦ D.p d i (((D.centralLift d a * y) * D.p d j) x))
        (D.z d (((D.centralLift d a * y) * D.p d j) x)) := by
      simpa only [D.p_sup d] using
        (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) _).1
    have hR : HasSum (fun i : DimIdx d ↦ D.p d i (((y * D.centralLift d a) * D.p d j) x))
        (D.z d (((y * D.centralLift d a) * D.p d j) x)) := by
      simpa only [D.p_sup d] using
        (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) _).1
    have hterm : ∀ i : DimIdx d,
        D.p d i (((D.centralLift d a * y) * D.p d j) x) =
          D.p d i (((y * D.centralLift d a) * D.p d j) x) := fun i ↦
      congrArg (fun T : H →L[ℂ] H ↦ T x) (by simpa only [mul_assoc] using hblock i j)
    simp_rw [hterm] at hL
    have heq := hL.unique hR
    have hfixL : D.z d * (D.centralLift d a * y) = D.centralLift d a * y := by
      rw [← mul_assoc, D.z_mul_centralLift d a]
    have hfixR : D.z d * (y * D.centralLift d a) = y * D.centralLift d a := by
      rw [← mul_assoc, M.mul_comm_of_mem_center (D.z_mem_center d) hy, mul_assoc,
        D.z_mul_centralLift d a]
    have h1 := congrArg (fun T : H →L[ℂ] H ↦ T (D.p d j x)) hfixL
    have h2 := congrArg (fun T : H →L[ℂ] H ↦ T (D.p d j x)) hfixR
    exact h1.symm.trans (heq.trans h2)
  ext x
  have h1 : HasSum (fun j : DimIdx d ↦ (D.centralLift d a * y) (D.p d j x))
      ((D.centralLift d a * y) (D.z d x)) := by
    simpa only [Function.comp_def, D.p_sup d] using
      ((hasSum_projSup_of_orth (fun j ↦ D.p_proj d j) (D.p_orth d) x).1).map
        (D.centralLift d a * y) (D.centralLift d a * y).continuous
  have h2 : HasSum (fun j : DimIdx d ↦ (y * D.centralLift d a) (D.p d j x))
      ((y * D.centralLift d a) (D.z d x)) := by
    simpa only [Function.comp_def, D.p_sup d] using
      ((hasSum_projSup_of_orth (fun j ↦ D.p_proj d j) (D.p_orth d) x).1).map
        (y * D.centralLift d a) (y * D.centralLift d a).continuous
  have hterm : ∀ j : DimIdx d,
      (D.centralLift d a * y) (D.p d j x) = (y * D.centralLift d a) (D.p d j x) := fun j ↦
    congrArg (fun T : H →L[ℂ] H ↦ T x) (hcol j)
  simp_rw [hterm] at h1
  have heq := h1.unique h2
  have hfixL : (D.centralLift d a * y) * D.z d = D.centralLift d a * y := by
    rw [mul_assoc, ← M.mul_comm_of_mem_center (D.z_mem_center d) hy, ← mul_assoc,
      D.centralLift_mul_z d a]
  have hfixR : (y * D.centralLift d a) * D.z d = y * D.centralLift d a := by
    rw [mul_assoc, D.centralLift_mul_z d a]
  exact (((congrArg (fun T : H →L[ℂ] H ↦ T x) hfixL).symm.trans heq).trans
    (congrArg (fun T : H →L[ℂ] H ↦ T x) hfixR)).symm

@[simp]
lemma centralLift_zero (d : Option ℕ) : D.centralLift d 0 = 0 := by
  ext x
  have h1 := D.hasSum_centralLift d 0 x
  simp only [mul_zero, zero_mul, zero_apply] at h1
  exact h1.unique hasSum_zero

lemma centralLift_add (d : Option ℕ) (a b : H →L[ℂ] H) :
    D.centralLift d (a + b) = D.centralLift d a + D.centralLift d b := by
  ext x
  have h1 := D.hasSum_centralLift d (a + b) x
  have h2 := (D.hasSum_centralLift d a x).add (D.hasSum_centralLift d b x)
  have hterm : ∀ i : DimIdx d, (D.u d i * (a + b) * star (D.u d i)) x =
      (D.u d i * a * star (D.u d i)) x + (D.u d i * b * star (D.u d i)) x := fun i ↦ by
    rw [mul_add, add_mul]; rfl
  simp_rw [hterm] at h1
  exact h1.unique h2

lemma centralLift_smul (d : Option ℕ) (c : ℂ) (a : H →L[ℂ] H) :
    D.centralLift d (c • a) = c • D.centralLift d a := by
  ext x
  have h1 := D.hasSum_centralLift d (c • a) x
  have h2 := (D.hasSum_centralLift d a x).const_smul c
  have hterm : ∀ i : DimIdx d, (D.u d i * (c • a) * star (D.u d i)) x =
      c • (D.u d i * a * star (D.u d i)) x := fun i ↦ by
    rw [mul_smul_comm, smul_mul_assoc]; rfl
  simp_rw [hterm] at h1
  exact h1.unique h2

lemma centralLift_sub (d : Option ℕ) (a b : H →L[ℂ] H) :
    D.centralLift d (a - b) = D.centralLift d a - D.centralLift d b := by
  rw [sub_eq_add_neg, D.centralLift_add, show -b = (-1 : ℂ) • b by simp, D.centralLift_smul,
    neg_one_smul, ← sub_eq_add_neg]

lemma centralLift_star (d : Option ℕ) (a : H →L[ℂ] H) :
    D.centralLift d (star a) = star (D.centralLift d a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have hL : HasSum (fun i : DimIdx d ↦ ⟪y, (D.u d i * star a * star (D.u d i)) x⟫_ℂ)
      ⟪y, D.centralLift d (star a) x⟫_ℂ := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (D.hasSum_centralLift d (star a) x).map (innerSL ℂ y) (innerSL ℂ y).continuous
  have hR0 : HasSum (fun i : DimIdx d ↦ ⟪x, (D.u d i * a * star (D.u d i)) y⟫_ℂ)
      ⟪x, D.centralLift d a y⟫_ℂ := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (D.hasSum_centralLift d a y).map (innerSL ℂ x) (innerSL ℂ x).continuous
  have hR : HasSum (fun i : DimIdx d ↦ ⟪(D.u d i * a * star (D.u d i)) y, x⟫_ℂ)
      ⟪D.centralLift d a y, x⟫_ℂ := by
    simpa only [Function.comp_def, inner_conj_symm] using
      hR0.map (starRingEnd ℂ) Complex.continuous_conj
  have hterm : ∀ i : DimIdx d,
      ⟪y, (D.u d i * star a * star (D.u d i)) x⟫_ℂ =
        ⟪(D.u d i * a * star (D.u d i)) y, x⟫_ℂ := fun i ↦ by
    rw [← inner_star_apply]
    simp only [star_mul, star_star, mul_assoc]
  simp_rw [hterm] at hL
  rw [inner_star_apply]
  exact hL.unique hR

@[simp]
lemma centralLift_p0 (d : Option ℕ) : D.centralLift d (D.p d (dimIdxZero d)) = D.z d := by
  ext x
  have h1 := D.hasSum_centralLift d (D.p d (dimIdxZero d)) x
  have h2 : HasSum (fun i : DimIdx d ↦ D.p d i x) (D.z d x) := by
    simpa only [D.p_sup d] using (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) x).1
  have hterm : ∀ i : DimIdx d,
      (D.u d i * D.p d (dimIdxZero d) * star (D.u d i)) x = D.p d i x := fun i ↦ by
    rw [D.u_mul_p0 d i, D.u_fin d i]
  simp_rw [hterm] at h1
  exact h1.unique h2

lemma centralLift_mul_central (d : Option ℕ) {z' : H →L[ℂ] H} (hz' : z' ∈ M.center) :
    D.centralLift d (z' * D.p d (dimIdxZero d)) = z' * D.z d := by
  ext x
  have h1 := D.hasSum_centralLift d (z' * D.p d (dimIdxZero d)) x
  have h2 : HasSum (fun i : DimIdx d ↦ z' (D.p d i x)) (z' (D.z d x)) := by
    simpa only [Function.comp_def, D.p_sup d] using
      ((hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) x).1).map z' z'.continuous
  have hterm : ∀ i : DimIdx d,
      (D.u d i * (z' * D.p d (dimIdxZero d)) * star (D.u d i)) x = z' (D.p d i x) := fun i ↦ by
    have h0 : D.u d i * (z' * D.p d (dimIdxZero d)) * star (D.u d i) = z' * D.p d i := by
      calc D.u d i * (z' * D.p d (dimIdxZero d)) * star (D.u d i)
          = (D.u d i * z') * (D.p d (dimIdxZero d) * star (D.u d i)) := by simp only [mul_assoc]
        _ = (z' * D.u d i) * star (D.u d i) := by
            rw [← M.mul_comm_of_mem_center hz' (D.u_mem d i), D.p0_mul_star_u d i]
        _ = z' * D.p d i := by rw [mul_assoc, D.u_fin d i]
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  simp_rw [hterm] at h1
  exact h1.unique h2

/-- Matrix coordinate $(i, j)$ of an operator $x \in \mathcal{B}(H)$ in the Type $\mathrm{I}_d$
homogeneous block of $M$: $\mathrm{matrixCoord}_d(i, j, x) =
\mathrm{centralLift}_d(u_{d,i}^* x u_{d,j})$. -/
noncomputable def matrixCoord (d : Option ℕ) (i j : DimIdx d) (x : H →L[ℂ] H) : H →L[ℂ] H :=
  D.centralLift d (star (D.u d i) * x * D.u d j)

lemma matrixCoord_mem_center (d : Option ℕ) (i j : DimIdx d) {x : H →L[ℂ] H} (hx : x ∈ M) :
    D.matrixCoord d i j x ∈ M.center := by
  refine D.centralLift_mem_center d (mul_mem (mul_mem (star_mem (D.u_mem d i)) hx) (D.u_mem d j)) ?_
  simp only [← mul_assoc, D.p0_mul_star_u d i]
  simp only [mul_assoc, D.u_mul_p0 d j]

lemma matrixCoord_mul_z (d : Option ℕ) (i j : DimIdx d) (x : H →L[ℂ] H) :
    D.matrixCoord d i j x * D.z d = D.matrixCoord d i j x :=
  D.centralLift_mul_z d _

lemma z_mul_matrixCoord (d : Option ℕ) (i j : DimIdx d) (x : H →L[ℂ] H) :
    D.z d * D.matrixCoord d i j x = D.matrixCoord d i j x :=
  D.z_mul_centralLift d _

lemma matrixCoord_mul_p0 (d : Option ℕ) (i j : DimIdx d) (x : H →L[ℂ] H) :
    D.matrixCoord d i j x * D.p d (dimIdxZero d) = star (D.u d i) * x * D.u d j := by
  refine D.centralLift_mul_p0 d ?_
  simp only [← mul_assoc, D.p0_mul_star_u d i]
  simp only [mul_assoc, D.u_mul_p0 d j]

lemma norm_matrixCoord_le (d : Option ℕ) (i j : DimIdx d) (x : H →L[ℂ] H) :
    ‖D.matrixCoord d i j x‖ ≤ ‖x‖ := by
  calc ‖D.matrixCoord d i j x‖
      ≤ ‖star (D.u d i) * x * D.u d j‖ := D.norm_centralLift_le d _
    _ ≤ ‖star (D.u d i) * x‖ * ‖D.u d j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖star (D.u d i)‖ * ‖x‖) * ‖D.u d j‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖x‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (D.norm_star_u_le_one d i) (norm_nonneg _))
          (D.norm_u_le_one d j) (norm_nonneg _) (by positivity)
    _ = ‖x‖ := by ring

@[simp]
lemma matrixCoord_zero (d : Option ℕ) (i j : DimIdx d) : D.matrixCoord d i j 0 = 0 := by
  simp only [matrixCoord, mul_zero, zero_mul, D.centralLift_zero]

lemma matrixCoord_add (d : Option ℕ) (i j : DimIdx d) (x y : H →L[ℂ] H) :
    D.matrixCoord d i j (x + y) = D.matrixCoord d i j x + D.matrixCoord d i j y := by
  simp only [matrixCoord, mul_add, add_mul, D.centralLift_add]

lemma matrixCoord_sub (d : Option ℕ) (i j : DimIdx d) (x y : H →L[ℂ] H) :
    D.matrixCoord d i j (x - y) = D.matrixCoord d i j x - D.matrixCoord d i j y := by
  simp only [matrixCoord, mul_sub, sub_mul, D.centralLift_sub]

lemma matrixCoord_smul (d : Option ℕ) (i j : DimIdx d) (c : ℂ) (x : H →L[ℂ] H) :
    D.matrixCoord d i j (c • x) = c • D.matrixCoord d i j x := by
  simp only [matrixCoord, mul_smul_comm, smul_mul_assoc, D.centralLift_smul]

lemma matrixCoord_star (d : Option ℕ) (i j : DimIdx d) (x : H →L[ℂ] H) :
    D.matrixCoord d i j (star x) = star (D.matrixCoord d j i x) := by
  unfold matrixCoord
  rw [← D.centralLift_star d]
  congr 1
  simp only [star_mul, star_star, mul_assoc]

lemma matrixCoord_matrixUnit (d : Option ℕ) (i j k l : DimIdx d) :
    D.matrixCoord d i j (D.u d k * star (D.u d l)) = if i = k ∧ j = l then D.z d else 0 := by
  unfold matrixCoord
  have hinner : star (D.u d i) * (D.u d k * star (D.u d l)) * D.u d j =
      (star (D.u d i) * D.u d k) * (star (D.u d l) * D.u d j) := by simp only [mul_assoc]
  rw [hinner, D.star_u_mul_u d i k, D.star_u_mul_u d l j]
  by_cases hik : i = k <;> by_cases hjl : j = l
  · subst hik; subst hjl
    simp only [↓reduceIte, and_self, (D.p_proj d (dimIdxZero d)).isIdempotentElem.eq,
      D.centralLift_p0 d]
  · simp only [hik, hjl, Ne.symm hjl, ↓reduceIte, and_false, mul_zero, D.centralLift_zero]
  · simp only [hik, hjl, ↓reduceIte, false_and, zero_mul, D.centralLift_zero]
  · simp only [hik, hjl, Ne.symm hjl, ↓reduceIte, and_self, mul_zero, D.centralLift_zero]

lemma matrixCoord_of_mem_center (d : Option ℕ) (i j : DimIdx d) {z' : H →L[ℂ] H}
    (hz' : z' ∈ M.center) :
    D.matrixCoord d i j z' = if i = j then z' * D.z d else 0 := by
  unfold matrixCoord
  have h1 : star (D.u d i) * z' * D.u d j = z' * (star (D.u d i) * D.u d j) := by
    rw [← M.mul_comm_of_mem_center hz' (star_mem (D.u_mem d i)), mul_assoc]
  rw [h1, D.star_u_mul_u d i j]
  split_ifs with hij
  · exact D.centralLift_mul_central d hz'
  · rw [mul_zero, D.centralLift_zero]

/-- Matrix multiplication identity for `matrixCoord` on vectors in $\mathrm{range}(p_{d,0})$. -/
lemma hasSum_matrixCoord_mul_of_mem_range_p0 (d : Option ℕ) (i j : DimIdx d) {x y : H →L[ℂ] H}
    (hx : x ∈ M) (hy : y ∈ M) {ξ : H} (hξ : D.p d (dimIdxZero d) ξ = ξ) :
    HasSum (fun k : DimIdx d ↦ (D.matrixCoord d i k x * D.matrixCoord d k j y) ξ)
      (D.matrixCoord d i j (x * y) ξ) := by
  have hterm : ∀ k : DimIdx d,
      (D.matrixCoord d i k x * D.matrixCoord d k j y) ξ =
        (star (D.u d i) * x) (D.p d k ((y * D.u d j) ξ)) := fun k ↦ by
    have h1 : D.matrixCoord d k j y ξ = (star (D.u d k) * y * D.u d j) ξ := by
      have h0 := congrArg (fun T : H →L[ℂ] H ↦ T ξ) (D.matrixCoord_mul_p0 d k j y)
      simpa only [mul_apply_eq_comp', hξ] using h0
    have h2 : D.p d (dimIdxZero d) ((star (D.u d k) * y * D.u d j) ξ) =
        (star (D.u d k) * y * D.u d j) ξ := by
      have h0 : D.p d (dimIdxZero d) * (star (D.u d k) * y * D.u d j) =
          star (D.u d k) * y * D.u d j := by
        simp only [← mul_assoc, D.p0_mul_star_u d k]
      exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) h0
    have h3 : D.matrixCoord d i k x ((star (D.u d k) * y * D.u d j) ξ) =
        (star (D.u d i) * x * D.u d k) ((star (D.u d k) * y * D.u d j) ξ) := by
      have h0 := congrArg (fun T : H →L[ℂ] H ↦ T ((star (D.u d k) * y * D.u d j) ξ))
        (D.matrixCoord_mul_p0 d i k x)
      change D.matrixCoord d i k x (D.p d (dimIdxZero d) ((star (D.u d k) * y * D.u d j) ξ)) = _
        at h0
      rwa [h2] at h0
    change D.matrixCoord d i k x (D.matrixCoord d k j y ξ) = _
    rw [h1, h3]
    have h4 : (star (D.u d i) * x * D.u d k) * (star (D.u d k) * y * D.u d j) =
        (star (D.u d i) * x) * D.p d k * (y * D.u d j) := by
      calc (star (D.u d i) * x * D.u d k) * (star (D.u d k) * y * D.u d j)
          = (star (D.u d i) * x) * (D.u d k * star (D.u d k)) * (y * D.u d j) := by
            simp only [mul_assoc]
        _ = (star (D.u d i) * x) * D.p d k * (y * D.u d j) := by rw [D.u_fin d k]
    exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) h4
  simp_rw [hterm]
  have hsum : HasSum (fun k : DimIdx d ↦ (star (D.u d i) * x) (D.p d k ((y * D.u d j) ξ)))
      ((star (D.u d i) * x) (D.z d ((y * D.u d j) ξ))) := by
    simpa only [Function.comp_def, D.p_sup d] using
      ((hasSum_projSup_of_orth (fun k ↦ D.p_proj d k) (D.p_orth d) ((y * D.u d j) ξ)).1).map
        (star (D.u d i) * x) (star (D.u d i) * x).continuous
  have htarget : (star (D.u d i) * x) (D.z d ((y * D.u d j) ξ)) =
      D.matrixCoord d i j (x * y) ξ := by
    have h0 : (star (D.u d i) * x) * D.z d * (y * D.u d j) =
        star (D.u d i) * (x * y) * D.u d j := by
      calc (star (D.u d i) * x) * D.z d * (y * D.u d j)
          = star (D.u d i) * x * (D.z d * y) * D.u d j := by simp only [mul_assoc]
        _ = star (D.u d i) * x * (y * D.z d) * D.u d j := by
            rw [M.mul_comm_of_mem_center (D.z_mem_center d) hy]
        _ = star (D.u d i) * (x * y) * (D.z d * D.u d j) := by simp only [mul_assoc]
        _ = star (D.u d i) * (x * y) * D.u d j := by rw [D.z_mul_u d j]
    have h1 := congrArg (fun T : H →L[ℂ] H ↦ T ξ) h0
    have h2 := congrArg (fun T : H →L[ℂ] H ↦ T ξ) (D.matrixCoord_mul_p0 d i j (x * y))
    simp only [mul_apply_eq_comp', hξ] at h2
    exact h1.trans h2.symm
  have _ := hx
  rwa [htarget] at hsum

/-- Column Parseval identity for `matrixCoord` on vectors in $\mathrm{range}(p_{d,0})$. -/
lemma hasSum_norm_sq_matrixCoord_of_mem_range_p0 (d : Option ℕ) (j : DimIdx d) {x : H →L[ℂ] H}
    (hx : x ∈ M) {ξ : H} (hξ : D.p d (dimIdxZero d) ξ = ξ) :
    HasSum (fun i : DimIdx d ↦ ‖D.matrixCoord d i j x ξ‖ ^ 2) (‖x (D.u d j ξ)‖ ^ 2) := by
  have hterm : ∀ i : DimIdx d, ‖D.matrixCoord d i j x ξ‖ ^ 2 = ‖D.p d i (x (D.u d j ξ))‖ ^ 2 := by
    intro i
    have h0 := congrArg (fun T : H →L[ℂ] H ↦ T ξ) (D.matrixCoord_mul_p0 d i j x)
    simp only [mul_apply_eq_comp', hξ] at h0
    rw [h0]
    exact congrArg (· ^ 2) (D.norm_star_u_apply d i (x (D.u d j ξ)))
  simp_rw [hterm]
  have hsum := (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) (x (D.u d j ξ))).2
  rw [D.p_sup d] at hsum
  have hfix : D.z d (x (D.u d j ξ)) = x (D.u d j ξ) := by
    have h0 : D.z d * (x * D.u d j) = x * D.u d j := by
      rw [← mul_assoc, M.mul_comm_of_mem_center (D.z_mem_center d) hx, mul_assoc, D.z_mul_u d j]
    exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) h0
  rwa [hfix] at hsum

/-- Column expansion of $x (u_{d,j} \xi)$ in terms of `matrixCoord` for
$\xi \in \mathrm{range}(p_{d,0})$. -/
lemma hasSum_matrixCoord_apply_of_mem_range_p0 (d : Option ℕ) (j : DimIdx d) {x : H →L[ℂ] H}
    (hx : x ∈ M) {ξ : H} (hξ : D.p d (dimIdxZero d) ξ = ξ) :
    HasSum (fun i : DimIdx d ↦ D.u d i (D.matrixCoord d i j x ξ)) (x (D.u d j ξ)) := by
  have hterm : ∀ i : DimIdx d, D.u d i (D.matrixCoord d i j x ξ) = D.p d i (x (D.u d j ξ)) := by
    intro i
    have h0 := congrArg (fun T : H →L[ℂ] H ↦ T ξ) (D.matrixCoord_mul_p0 d i j x)
    simp only [mul_apply_eq_comp', hξ] at h0
    rw [h0]
    have h1 : D.u d i * (star (D.u d i) * x * D.u d j) = D.p d i * (x * D.u d j) := by
      calc D.u d i * (star (D.u d i) * x * D.u d j)
          = (D.u d i * star (D.u d i)) * (x * D.u d j) := by simp only [mul_assoc]
        _ = D.p d i * (x * D.u d j) := by rw [D.u_fin d i]
    exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) h1
  simp_rw [hterm]
  have hsum := (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) (x (D.u d j ξ))).1
  rw [D.p_sup d] at hsum
  have hfix : D.z d (x (D.u d j ξ)) = x (D.u d j ξ) := by
    have h0 : D.z d * (x * D.u d j) = x * D.u d j := by
      rw [← mul_assoc, M.mul_comm_of_mem_center (D.z_mem_center d) hx, mul_assoc, D.z_mul_u d j]
    exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) h0
  rwa [hfix] at hsum

end TypeIDecomp

end TypeIDecompSection

end Plancherel

end TopologicalGroup
