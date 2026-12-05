module

public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothBott
public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothCalculus
public import PaperLib.Analysis.OperatorAlgebraClassification.ChernInvariance
public import PaperLib.Analysis.OperatorAlgebraClassification.ChernProd

import PaperLib.Analysis.OperatorAlgebraClassification.InductiveLimit

/-!
# Algebraic Chern Character on $K_0(A_\theta)$ and Commutative Functoriality

Constructs the canonical Chern character group homomorphism
`torusChernHom hθ : StarProjection.OrderedK0 (TorusModel n θ) →+ ExtForm n` for every alternating
matrix $\theta \in \mathrm{M}_n(\mathbb{R})$ by lifting $C^*$-matrix projections to
`SmoothTorus n θ` via `smoothRoundProj`. On the commutative $n$-torus `TorusModel n 0`, establishes
orthogonal-projection additivity, coordinate-permutation equivariance, left/right smooth embeddings,
and step-inclusion compatibility.

## Main declarations

- **Smooth lifting & Chern character**: `CStarAlgebra.exists_smoothProj_of_proj`,
  `CStarAlgebra.matrixProjChern`, `CStarAlgebra.torusChernMonoidHom`, `CStarAlgebra.torusChernHom`,
  `CStarAlgebra.torusChernHom_smoothProj`, `CStarAlgebra.torusChernHom_empty_re`,
  `CStarAlgebra.torusChernHom_odd`, `CStarAlgebra.torusChernHom_k0Unit`.
- **Commutative functoriality**: `CStarAlgebra.chernChar_add_of_orthog`,
  `CStarAlgebra.smoothPermEquiv`, `CStarAlgebra.torusPermEquiv`, `CStarAlgebra.permFinsetSign`,
  `CStarAlgebra.SmoothTraceAlg.chernChar_perm`, `CStarAlgebra.torusChernHom_perm`,
  `CStarAlgebra.smoothEmbedLeft`, `CStarAlgebra.smoothEmbedRight`, `CStarAlgebra.torusZeroStepIncl`,
  `CStarAlgebra.torusChernHom_stepIncl`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

/-! ### Smooth Projection Lifting and `torusChernHom` -/

section TorusChernHom

/-- Every unital $*$-algebra homomorphism between $C^*$-algebras is continuous ($1$-Lipschitz). -/
lemma continuous_of_starAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) : Continuous φ := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _)

private lemma norm_proj_le_one {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {m : ℕ} {p : Matrix (Fin m) (Fin m) R} (hp : IsStarProjection p) :
    ‖CStarMatrix.ofMatrix p‖ ≤ 1 := by
  let P : CStarMatrix (Fin m) (Fin m) R := CStarMatrix.ofMatrix p
  have hP : IsStarProjection P := hp.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := R))
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc ‖P‖ * ‖P‖ = ‖star P * P‖ := (CStarRing.norm_star_mul_self (x := P)).symm
      _ = ‖P * P‖ := by rw [hP.2.star_eq]
      _ = ‖P‖ := by rw [hP.1.eq]
  nlinarith [norm_nonneg P]

private lemma stablyEquiv_of_norm_sub_lt_one {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {m : ℕ} {p q : Matrix (Fin m) (Fin m) R}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hdist : ‖CStarMatrix.ofMatrix p - CStarMatrix.ofMatrix q‖ < 1) :
    StarProjection.StablyEquiv (StarProjection.MatrixProjection.mk p hp)
      (StarProjection.MatrixProjection.mk q hq) := by
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := R)
  let P := e p
  let Q := e q
  have hP : IsStarProjection P := hp.map e
  have hQ : IsStarProjection Q := hq.map e
  let u := hP.closeProjUnitary hQ hdist
  have hconj : (u : CStarMatrix (Fin m) (Fin m) R) * P * star (u : _) = Q :=
    hP.closeProjUnitary_conj hQ hdist
  let v : Matrix (Fin m) (Fin m) R := e.symm ((u : _) * P)
  have hev : e v = u.1 * P := e.apply_symm_apply _
  refine ⟨v, ?_, ?_⟩
  · change vᴴ * v = p
    apply EquivLike.injective e
    rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, hev, star_mul, hP.2.star_eq, mul_assoc,
      ← mul_assoc (star u.1), u.2.1, one_mul, hP.1.eq]
  · change v * vᴴ = q
    apply EquivLike.injective e
    rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, hev, star_mul, hP.2.star_eq,
      ← mul_assoc, mul_assoc u.1 P P, hP.1.eq]
    exact hconj

/-- Every $C^*$-matrix projection over `TorusModel n θ` is approximated within $C^*$-matrix
distance strictly less than $1$ by the image of a smooth projection over `SmoothTorus n θ`. -/
theorem exists_smoothProj_of_proj {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (p : Matrix (Fin m) (Fin m) (TorusModel n θ)) (hp : IsStarProjection p) :
    ∃ (Q : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (_hQ : IsStarProjection Q),
      ‖CStarMatrix.ofMatrix p - smoothMatToCStar hθ Q‖ < 1 := by
  let ε : ℝ := (1 / 64 : ℝ) / (((m : ℝ) + 1) ^ 2)
  have hε : 0 < ε := by positivity
  have hex : ∀ i j : Fin m, ∃ f : SmoothTorus n θ, ‖p i j - smoothToTorusModel hθ f‖ < ε :=
    fun i j ↦ smoothToTorusModel_dense hθ (p i j) hε
  let B₀ : Matrix (Fin m) (Fin m) (SmoothTorus n θ) := fun i j ↦ (hex i j).choose
  let A : Matrix (Fin m) (Fin m) (SmoothTorus n θ) := (1 / 2 : ℂ) • (B₀ + B₀ᴴ)
  have hAsa : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_one, map_ofNat, add_comm]
  let P : CStarMatrix (Fin m) (Fin m) (TorusModel n θ) := CStarMatrix.ofMatrix p
  have hP_le : ‖P‖ ≤ 1 := norm_proj_le_one hp
  have hB₀_lt : ‖smoothMatToCStar hθ B₀ - P‖ < 1 / 64 := by
    have hsum := norm_cstarMatrix_le_sum_entries (smoothMatToCStar hθ B₀ - P)
    have hterm : ∀ i j : Fin m, ‖(smoothMatToCStar hθ B₀ - P) i j‖ < ε := fun i j ↦ by
      have hsub : (smoothMatToCStar hθ B₀ - P) i j = -(p i j - smoothToTorusModel hθ (B₀ i j)) := by
        change smoothToTorusModel hθ (B₀ i j) - p i j = _
        abel
      rw [hsub, norm_neg]
      exact (hex i j).choose_spec
    have hle : ∑ i : Fin m, ∑ j : Fin m, ‖(smoothMatToCStar hθ B₀ - P) i j‖ ≤
        ((m : ℝ) ^ 2) * ε := by
      calc ∑ i : Fin m, ∑ j : Fin m, ‖(smoothMatToCStar hθ B₀ - P) i j‖
          ≤ ∑ _i : Fin m, ∑ _j : Fin m, ε :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hterm i j).le
        _ = ((m : ℝ) ^ 2) * ε := by simp [sq, mul_assoc]
    have hm_lt : (m : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul : ((m : ℝ) ^ 2) * ε < 1 / 64 := by
      dsimp only [ε]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  let E := smoothMatToCStar hθ A - P
  have hE_eq : E = (1 / 2 : ℂ) • ((smoothMatToCStar hθ B₀ - P) +
      star (smoothMatToCStar hθ B₀ - P)) := by
    have hPsa : star P = P := by
      change star (CStarMatrix.ofMatrixStarAlgEquiv p) = CStarMatrix.ofMatrixStarAlgEquiv p
      rw [← map_star, hp.2.star_eq]
    have hBsa : smoothMatToCStar hθ B₀ᴴ = star (smoothMatToCStar hθ B₀) := by
      rw [← map_star]; rfl
    simp only [E, A, map_smul, map_add, hBsa, star_sub, hPsa]
    module
  have hE_lt : ‖E‖ < 1 / 64 := by
    rw [hE_eq, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have htri := norm_add_le (smoothMatToCStar hθ B₀ - P) (star (smoothMatToCStar hθ B₀ - P))
    rw [norm_star] at htri
    linarith
  have hA_eq : smoothMatToCStar hθ A = P + E := by simp [E]
  have hPsq : P * P = P := by
    change CStarMatrix.ofMatrixStarAlgEquiv p * CStarMatrix.ofMatrixStarAlgEquiv p =
      CStarMatrix.ofMatrixStarAlgEquiv p
    rw [← map_mul, hp.1.eq]
  have hAsq_eq : smoothMatToCStar hθ (A * A - A) = P * E + E * P + E * E - E := by
    rw [map_sub, map_mul, hA_eq, add_mul, mul_add, mul_add, hPsq]
    abel
  have hAsq_le : ‖smoothMatToCStar hθ (A * A - A)‖ ≤ 3 * ‖E‖ + ‖E‖ ^ 2 := by
    rw [hAsq_eq]
    have h1 := norm_sub_le (P * E + E * P + E * E) E
    have h2 := norm_add_le (P * E + E * P) (E * E)
    have h3 := norm_add_le (P * E) (E * P)
    have hPE : ‖P * E‖ ≤ ‖E‖ := (norm_mul_le P E).trans (by nlinarith [norm_nonneg E])
    have hEP : ‖E * P‖ ≤ ‖E‖ := (norm_mul_le E P).trans (by nlinarith [norm_nonneg E])
    have hEE : ‖E * E‖ ≤ ‖E‖ ^ 2 := by rw [sq]; exact norm_mul_le E E
    linarith
  have hAsq_lt : ‖smoothMatToCStar hθ (A * A - A)‖ < 1 / 16 := by nlinarith [norm_nonneg E]
  have hAsq_lt4 : ‖smoothMatToCStar hθ (A * A - A)‖ < 1 / 4 := by linarith
  let Q := smoothRoundProj hθ A hAsq_lt4
  have hQ : IsStarProjection Q := smoothRoundProj_isStarProjection hθ hAsa hAsq_lt4
  refine ⟨Q, hQ, ?_⟩
  have h1_le : ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ ≤ 1 := by
    have hs : ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ *
        ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ =
        ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ := by
      simpa using (CStarRing.norm_star_mul_self
        (x := (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ)))).symm
    nlinarith [norm_nonneg (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))]
  have h2A_le : ‖smoothMatToCStar hθ ((2 : ℂ) • A - 1)‖ ≤ 4 := by
    rw [map_sub, map_smul, map_one, hA_eq]
    have htri1 := norm_sub_le ((2 : ℂ) • (P + E)) 1
    rw [norm_smul, Complex.norm_ofNat] at htri1
    have htri2 := norm_add_le P E
    linarith
  have hQA_le : ‖smoothMatToCStar hθ (Q - A)‖ ≤ 2 / 3 := by
    have hbd := norm_smoothRoundProj_sub_le hθ A hAsq_lt4
    have hfrac : 4 * ‖smoothMatToCStar hθ (A * A - A)‖ /
        (1 - 4 * ‖smoothMatToCStar hθ (A * A - A)‖) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmul1 : (1 / 2 : ℝ) * ‖smoothMatToCStar hθ ((2 : ℂ) • A - 1)‖ ≤ 2 := by linarith
    have hmul2 : (1 / 2 : ℝ) * ‖smoothMatToCStar hθ ((2 : ℂ) • A - 1)‖ *
        (4 * ‖smoothMatToCStar hθ (A * A - A)‖ /
          (1 - 4 * ‖smoothMatToCStar hθ (A * A - A)‖)) ≤ 2 * (1 / 3) :=
      mul_le_mul hmul1 hfrac (div_nonneg (by positivity) (by linarith)) (by norm_num)
    linarith
  have hsplit : P - smoothMatToCStar hθ Q = -E - smoothMatToCStar hθ (Q - A) := by
    rw [map_sub]; simp only [E]; abel
  calc ‖P - smoothMatToCStar hθ Q‖
      = ‖-E - smoothMatToCStar hθ (Q - A)‖ := by rw [hsplit]
    _ ≤ ‖-E‖ + ‖smoothMatToCStar hθ (Q - A)‖ := norm_sub_le _ _
    _ = ‖E‖ + ‖smoothMatToCStar hθ (Q - A)‖ := by rw [norm_neg]
    _ < 1 := by linarith

/-- Stably equivalent smooth matrix projections over `TorusModel n θ` share Chern characters. -/
lemma smoothProj_chernChar_eq_of_stablyEquiv {n m₁ m₂ : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    {P : Matrix (Fin m₁) (Fin m₁) (SmoothTorus n θ)}
    {Q : Matrix (Fin m₂) (Fin m₂) (SmoothTorus n θ)}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hst : StarProjection.StablyEquiv
      (StarProjection.MatrixProjection.mk (P.map (smoothToTorusModel hθ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (smoothToTorusModel hθ) hP))
      (StarProjection.MatrixProjection.mk (Q.map (smoothToTorusModel hθ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (smoothToTorusModel hθ) hQ))) :
    ((SmoothTorus.smoothTraceAlg n θ).matrix m₁).chernChar P =
      ((SmoothTorus.smoothTraceAlg n θ).matrix m₂).chernChar Q := by
  rcases hst with ⟨U, hU'U, hUU⟩
  obtain ⟨V, W, hVW, hWV⟩ := smoothMvn_of_cstarMvn hθ hQ hP hUU hU'U
  exact ((SmoothTorus.smoothTraceAlg n θ).chernChar_matrix_eq_of_mvn
    hQ.1.eq hP.1.eq hVW hWV).symm

/-- Every matrix projection over `TorusModel n θ` is stably equivalent to a smooth matrix lift. -/
lemma exists_smoothLift_stablyEquiv {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (P : StarProjection.MatrixProjection (TorusModel n θ)) :
    ∃ (Q : Matrix (Fin P.size) (Fin P.size) (SmoothTorus n θ)) (hQ : IsStarProjection Q),
      StarProjection.StablyEquiv P
        (StarProjection.MatrixProjection.mk (Q.map (smoothToTorusModel hθ))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix
            (smoothToTorusModel hθ) hQ)) := by
  obtain ⟨Q, hQ, hdist⟩ := exists_smoothProj_of_proj hθ P.proj P.isStarProjection
  refine ⟨Q, hQ, ?_⟩
  have hst := stablyEquiv_of_norm_sub_lt_one P.isStarProjection
    (StarProjection.MatrixProjection.isStarProjection_map_matrix (smoothToTorusModel hθ) hQ) hdist
  simpa only [StarProjection.MatrixProjection.mk_proj] using hst

/-- Smooth Chern character evaluated on a matrix projection over `TorusModel n θ` via a stably
equivalent smooth lift. -/
noncomputable def matrixProjChern {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (P : StarProjection.MatrixProjection (TorusModel n θ)) : ExtForm n :=
  ((SmoothTorus.smoothTraceAlg n θ).matrix P.size).chernChar
    (exists_smoothLift_stablyEquiv hθ P).choose

/-- `matrixProjChern hθ P` agrees with the smooth Chern character of any stably equivalent lift. -/
lemma matrixProjChern_eq_of_smoothLift {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {P : StarProjection.MatrixProjection (TorusModel n θ)}
    {Q : Matrix (Fin m) (Fin m) (SmoothTorus n θ)} (hQ : IsStarProjection Q)
    (hst : StarProjection.StablyEquiv P
      (StarProjection.MatrixProjection.mk (Q.map (smoothToTorusModel hθ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel hθ) hQ))) :
    matrixProjChern hθ P = ((SmoothTorus.smoothTraceAlg n θ).matrix m).chernChar Q := by
  have hch := (exists_smoothLift_stablyEquiv hθ P).choose_spec
  exact smoothProj_chernChar_eq_of_stablyEquiv hθ hch.choose hQ (hch.choose_spec.symm.trans hst)

private lemma finBlockDiag_eq_reindex_fromBlocks {m₁ m₂ : ℕ} {E : Type*} [Zero E]
    (p : Matrix (Fin m₁) (Fin m₁) E) (q : Matrix (Fin m₂) (Fin m₂) E) :
    Matrix.finBlockDiag p q =
      Matrix.reindex (finSumFinEquiv (m := m₁) (n := m₂)) (finSumFinEquiv (m := m₁) (n := m₂))
        (Matrix.fromBlocks p 0 0 q) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
    simp [Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks]

/-- Additive monoid homomorphism on `ProjectionMonoid (TorusModel n θ)` induced by the smooth
algebraic Chern character. -/
noncomputable def torusChernMonoidHom {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    StarProjection.ProjectionMonoid (TorusModel n θ) →+ ExtForm n where
  toFun := Quotient.lift (matrixProjChern hθ) fun P₁ P₂ h ↦ by
    have h2 := (exists_smoothLift_stablyEquiv hθ P₂).choose_spec
    exact matrixProjChern_eq_of_smoothLift hθ h2.choose (h.trans h2.choose_spec)
  map_zero' := by
    change matrixProjChern hθ StarProjection.MatrixProjection.zero = 0
    have hst : StarProjection.StablyEquiv StarProjection.MatrixProjection.zero
        (StarProjection.MatrixProjection.mk
          ((0 : Matrix (Fin 0) (Fin 0) (SmoothTorus n θ)).map (smoothToTorusModel hθ))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix
            (smoothToTorusModel hθ) (.zero _))) := by
      have hmk : StarProjection.MatrixProjection.mk
            ((0 : Matrix (Fin 0) (Fin 0) (SmoothTorus n θ)).map (smoothToTorusModel hθ))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix
              (smoothToTorusModel hθ) (.zero _)) = StarProjection.MatrixProjection.zero :=
        StarProjection.MatrixProjection.eq_of_size_eq rfl fun i _ ↦ i.elim0
      rw [hmk]
      exact StarProjection.StablyEquiv.refl _
    rw [matrixProjChern_eq_of_smoothLift hθ (.zero _) hst, SmoothTraceAlg.chernChar_zero_elem]
  map_add' x y := by
    refine StarProjection.ProjectionMonoid.ind (fun P₁ ↦
      StarProjection.ProjectionMonoid.ind (fun P₂ ↦ ?_) y) x
    change matrixProjChern hθ (P₁.blockSum P₂) = matrixProjChern hθ P₁ + matrixProjChern hθ P₂
    let Q₁ := (exists_smoothLift_stablyEquiv hθ P₁).choose
    have hQ₁ := (exists_smoothLift_stablyEquiv hθ P₁).choose_spec
    let Q₂ := (exists_smoothLift_stablyEquiv hθ P₂).choose
    have hQ₂ := (exists_smoothLift_stablyEquiv hθ P₂).choose_spec
    have hQ12 : IsStarProjection (Matrix.finBlockDiag Q₁ Q₂) :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hQ₁.choose hQ₂.choose
    have hmap : (Matrix.finBlockDiag Q₁ Q₂).map (smoothToTorusModel hθ) =
        Matrix.finBlockDiag (Q₁.map (smoothToTorusModel hθ)) (Q₂.map (smoothToTorusModel hθ)) := by
      ext i j
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
        simp [Matrix.map_apply]
    have hst : StarProjection.StablyEquiv (P₁.blockSum P₂)
        (StarProjection.MatrixProjection.mk
          ((Matrix.finBlockDiag Q₁ Q₂).map (smoothToTorusModel hθ))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix
            (smoothToTorusModel hθ) hQ12)) := by
      have hmk : StarProjection.MatrixProjection.mk
            ((Matrix.finBlockDiag Q₁ Q₂).map (smoothToTorusModel hθ))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix
              (smoothToTorusModel hθ) hQ12) =
          (StarProjection.MatrixProjection.mk (Q₁.map (smoothToTorusModel hθ))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix
              (smoothToTorusModel hθ) hQ₁.choose)).blockSum
          (StarProjection.MatrixProjection.mk (Q₂.map (smoothToTorusModel hθ))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix
              (smoothToTorusModel hθ) hQ₂.choose)) :=
        StarProjection.MatrixProjection.mk_eq_mk_iff.mpr hmap
      rw [hmk]
      exact hQ₁.choose_spec.blockSum hQ₂.choose_spec
    rw [matrixProjChern_eq_of_smoothLift hθ hQ12 hst, finBlockDiag_eq_reindex_fromBlocks,
      (SmoothTorus.smoothTraceAlg n θ).chernChar_blockDiag]
    rfl

/-- The algebraic Chern character homomorphism $K_0(A_\theta) \to \Lambda^\bullet(\mathbb{C}^n)$. -/
noncomputable def torusChernHom {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating) :
    StarProjection.OrderedK0 (TorusModel n θ) →+ ExtForm n :=
  StarProjection.OrderedK0.lift (torusChernMonoidHom hθ)

/-- `torusChernHom hθ` on the class of a smooth projection equals its algebraic Chern character. -/
@[simp] theorem torusChernHom_smoothProj {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Q : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hQ : IsStarProjection Q) :
    torusChernHom hθ
        (StarProjection.k0OfProj (Q.map (smoothToTorusModel hθ))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix
            (smoothToTorusModel hθ) hQ)) =
      ((SmoothTorus.smoothTraceAlg n θ).matrix m).chernChar Q := by
  rw [torusChernHom, StarProjection.k0OfProj_def, StarProjection.OrderedK0.lift_toOrderedK0]
  change matrixProjChern hθ (StarProjection.MatrixProjection.mk (Q.map (smoothToTorusModel hθ))
    (StarProjection.MatrixProjection.isStarProjection_map_matrix (smoothToTorusModel hθ) hQ)) = _
  exact matrixProjChern_eq_of_smoothLift hθ hQ (StarProjection.StablyEquiv.refl _)

/-- The real part of the degree-$0$ component of `torusChernHom hθ` is the $K_0$-trace. -/
theorem torusChernHom_empty_re {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (x : StarProjection.OrderedK0 (TorusModel n θ)) :
    (torusChernHom hθ x ∅).re = (torusTrace_isTracialState n θ).k0TraceHom x := by
  let f₁ : StarProjection.OrderedK0 (TorusModel n θ) →+ ℝ :=
    { toFun := fun g ↦ (torusChernHom hθ g ∅).re
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  change f₁ x = (torusTrace_isTracialState n θ).k0TraceHom x
  refine DFunLike.congr_fun (StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z) x
  obtain ⟨Q, hQ, hst⟩ := exists_smoothLift_stablyEquiv hθ P
  have hk0 : StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P) =
      StarProjection.k0OfProj (Q.map (smoothToTorusModel hθ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel hθ) hQ) := by
    rw [StarProjection.k0OfProj_def]
    exact congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr hst)
  rw [hk0]
  dsimp only [f₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [torusChernHom_smoothProj hθ Q hQ, SmoothTraceAlg.chernChar_empty,
    (torusTrace_isTracialState n θ).k0TraceHom_k0OfProj, PositiveLinearMap.matrixTraceSum_def]
  congr 1
  rw [SmoothTraceAlg.matrix_tr_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothTorus.smoothTraceAlg_tr, Matrix.map_apply, torusTrace_smoothToTorusModel hθ]

/-- Every odd-degree component of `torusChernHom hθ` vanishes. -/
theorem torusChernHom_odd {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (x : StarProjection.OrderedK0 (TorusModel n θ)) {s : Finset (Fin n)} (hs : Odd s.card) :
    torusChernHom hθ x s = 0 := by
  let f : StarProjection.OrderedK0 (TorusModel n θ) →+ ℂ :=
    { toFun := fun g ↦ torusChernHom hθ g s
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  change f x = (0 : StarProjection.OrderedK0 (TorusModel n θ) →+ ℂ) x
  refine DFunLike.congr_fun (StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z) x
  obtain ⟨Q, hQ, hst⟩ := exists_smoothLift_stablyEquiv hθ P
  have hk0 : StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P) =
      StarProjection.k0OfProj (Q.map (smoothToTorusModel hθ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel hθ) hQ) := by
    rw [StarProjection.k0OfProj_def]
    exact congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr hst)
  rw [hk0]
  dsimp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
  rw [torusChernHom_smoothProj hθ Q hQ]
  exact ((SmoothTorus.smoothTraceAlg n θ).matrix P.size).chernChar_odd Q hs

/-- `torusChernHom hθ` maps the unit class $[1]_0$ to the unit $0$-form `Pi.single ∅ 1`. -/
@[simp] theorem torusChernHom_k0Unit {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    torusChernHom hθ (StarProjection.k0Unit (TorusModel n θ)) = Pi.single ∅ 1 := by
  let Q : Matrix (Fin 1) (Fin 1) (SmoothTorus n θ) := 1
  have hQ : IsStarProjection Q := .one _
  have hmap : Q.map (smoothToTorusModel hθ) = (1 : Matrix (Fin 1) (Fin 1) (TorusModel n θ)) := by
    ext i j; fin_cases i; fin_cases j; simp [Q]
  have hk0 : StarProjection.k0Unit (TorusModel n θ) =
      StarProjection.k0OfProj (Q.map (smoothToTorusModel hθ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel hθ) hQ) := by
    have h1 : StarProjection.k0OfProj (1 : Matrix (Fin 1) (Fin 1) (TorusModel n θ)) (.one _) =
        StarProjection.k0Unit (TorusModel n θ) := by
      rw [StarProjection.k0OfProj_one, one_nsmul]
    rw [← h1]
    exact (k0OfProj_eq_of_eq _ (.one _) hmap).symm
  rw [hk0, torusChernHom_smoothProj hθ Q hQ]
  ext s
  by_cases hs : s = ∅
  · subst hs
    rw [SmoothTraceAlg.chernChar_empty, SmoothTraceAlg.matrix_tr_apply, Fin.sum_univ_one]
    simp [Q]
  · rw [Pi.single_eq_of_ne hs, SmoothTraceAlg.chernChar_def, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    cases r with
    | zero =>
      exact ((SmoothTorus.smoothTraceAlg n θ).matrix 1).chernDeg_eq_zero_of_ne_card 0 Q
        (by simp [Finset.card_eq_zero.not.mpr hs])
    | succ r =>
      have hd0 : ((SmoothTorus.smoothTraceAlg n θ).matrix 1).formDiff (formOf0 Q) = 0 := by
        funext u
        rw [SmoothTraceAlg.formDiff_of0]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs
        · ext i j k; fin_cases i; fin_cases j
          rw [SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv]
          by_cases hk : k = 0
          · subst hk; simp [Q, SmoothTorus.one_coeff]
          · simp [Q, SmoothTorus.one_coeff, hk]
        · rfl
      have hpow0 : formPow (((SmoothTorus.smoothTraceAlg n θ).matrix 1).formDiff (formOf0 Q))
          (2 * (r + 1)) = 0 := by
        rw [hd0, Nat.mul_succ, formPow_succ, formMul_zero_right]
      rw [SmoothTraceAlg.chernDeg_def, hpow0, formMul_zero_right]
      simp

end TorusChernHom

/-! ### Commutative Torus Functoriality -/

section CommutativeTorusChern

/-- Additivity of `chernChar` for orthogonal matrix idempotents ($p q = q p = 0$). -/
theorem chernChar_add_of_orthog {n m : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p q : Matrix (Fin m) (Fin m) E}
    (hp : p * p = p) (hq : q * q = q) (hpq : p * q = 0) (hqp : q * p = 0) :
    (S.matrix m).chernChar (p + q) = (S.matrix m).chernChar p + (S.matrix m).chernChar q := by
  let e := finSumFinEquiv (m := m) (n := m)
  let v : Matrix (Fin m) (Fin (m + m)) E := fun i j ↦ Sum.elim (p i) (q i) (e.symm j)
  let w : Matrix (Fin (m + m)) (Fin m) E :=
    fun i j ↦ Sum.elim (fun a ↦ p a j) (fun b ↦ q b j) (e.symm i)
  have hvw : v * w = p + q := by
    ext i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    simp only [v, w, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    change (p * p) i j + (q * q) i j = (p + q) i j
    rw [hp, hq]; rfl
  have hwv : w * v = Matrix.reindex e e (Matrix.fromBlocks p 0 0 q) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : e.symm i with
    | inl a =>
      cases hj : e.symm j with
      | inl b =>
        simp only [v, w, hi, hj, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
        change (p * p) a b = p a b; rw [hp]
      | inr b =>
        simp only [v, w, hi, hj, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        change (p * q) a b = 0; rw [hpq]; rfl
    | inr a =>
      cases hj : e.symm j with
      | inl b =>
        simp only [v, w, hi, hj, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        change (q * p) a b = 0; rw [hqp]; rfl
      | inr b =>
        simp only [v, w, hi, hj, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
        change (q * q) a b = q a b; rw [hq]
  have hpq_id : (p + q) * (p + q) = p + q := by
    rw [add_mul, mul_add, mul_add, hp, hq, hpq, hqp, add_zero, zero_add]
  have hbl_id : Matrix.reindex e e (Matrix.fromBlocks p 0 0 q) *
      Matrix.reindex e e (Matrix.fromBlocks p 0 0 q) =
      Matrix.reindex e e (Matrix.fromBlocks p 0 0 q) := by
    have hrm := (map_mul (Matrix.reindexAlgEquiv ℂ E e)
      (Matrix.fromBlocks p 0 0 q) (Matrix.fromBlocks p 0 0 q)).symm
    change Matrix.reindex e e (Matrix.fromBlocks p 0 0 q) *
        Matrix.reindex e e (Matrix.fromBlocks p 0 0 q) = _ at hrm
    simp only [hrm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hp, hq]
    rfl
  rw [S.chernChar_matrix_eq_of_mvn hpq_id hbl_id hvw hwv, S.chernChar_blockDiag]

/-- The Moyal phase vanishes to $1$ at parameter $\theta = 0$. -/
lemma moyalPhase_zero_mat {n : ℕ} (k l : Fin n → ℤ) :
    moyalPhase (0 : Matrix (Fin n) (Fin n) ℝ) k l = 1 := by
  rw [moyalPhase_def, skewForm_eq_of_isAlternating Matrix.isAlternating_zero]
  simp

/-- The Weyl half-phase vanishes to $1$ at parameter $\theta = 0$. -/
lemma weylHalfPhase_zero_mat {n : ℕ} (k : Fin n → ℤ) :
    weylHalfPhase (0 : Matrix (Fin n) (Fin n) ℝ) k = 1 := by
  change Complex.exp (-(Real.pi : ℂ) * Complex.I *
    ((∑ a : Fin n, ∑ b : Fin n,
      if a < b then (k a : ℝ) * (k b : ℝ) * (0 : Matrix (Fin n) (Fin n) ℝ) a b else 0 : ℝ) : ℂ)) =
    1
  simp

/-- At $\theta = 0$, the Weyl basis element `weylBasis n 0 k` equals `torusMonomial n 0 k`. -/
lemma weylBasis_zero_mat_eq_monomial {n : ℕ} (k : Fin n → ℤ) :
    weylBasis n 0 k = torusMonomial n 0 k := by
  change weylHalfPhase (0 : Matrix (Fin n) (Fin n) ℝ) k • torusMonomial n 0 k = _
  rw [weylHalfPhase_zero_mat, one_smul]

/-- Multiplicativity of the Weyl basis at $\theta = 0$. -/
lemma weylBasis_zero_mat_mul {n : ℕ} (k l : Fin n → ℤ) :
    weylBasis n 0 k * weylBasis n 0 l = weylBasis n 0 (k + l) := by
  rw [weylBasis_mul Matrix.isAlternating_zero, moyalPhase_zero_mat, one_smul]

/-- At $\theta = 0$, `weylBasis n 0 (Pi.single a c)` equals the $c$-th power of generator $a$. -/
lemma weylBasis_zero_mat_single {n : ℕ} (a : Fin n) (c : ℤ) :
    weylBasis n 0 (Pi.single a c) = ((torusGen n 0 a ^ c : unitary (TorusModel n 0)) : _) := by
  rw [weylBasis_zero_mat_eq_monomial, torusMonomial_def]
  have h1 : (List.ofFn fun j : Fin n ↦
      (torusGen n 0 j ^ (Pi.single (M := fun _ ↦ ℤ) a c j) : unitary (TorusModel n 0))).prod =
      torusGen n 0 a ^ c := by
    have haux : ∀ (l : List (Fin n)) (hnd : l.Nodup),
        (l.map fun j ↦
          (torusGen n 0 j ^ (Pi.single (M := fun _ ↦ ℤ) a c j) : unitary (TorusModel n 0))).prod =
          if a ∈ l then torusGen n 0 a ^ c else 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2]
        by_cases hxa : x = a
        · subst hxa
          simp [hnd.1]
        · have hne : a ≠ x := Ne.symm hxa
          simp [hne]
    rw [List.ofFn_eq_map, haux (List.finRange n) (List.nodup_finRange n)]
    simp
  rw [h1]

/-- Coordinate permutation $*$-automorphism of `SmoothTorus n 0`. -/
noncomputable def smoothPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SmoothTorus n 0 ≃⋆ₐ[ℂ] SmoothTorus n 0 where
  toFun f :=
    ⟨fun k ↦ f.coeff (k ∘ σ), fun d ↦ by
      let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.arrowCongr σ (Equiv.refl ℤ)
      rw [← e.summable_iff]
      refine (f.summable_weight d).congr fun k ↦ ?_
      have hlen' : latLen (e k) = latLen k := by
        simpa [latLen_def, e] using Equiv.sum_comp σ.symm fun b ↦ (k b).natAbs
      have hcomp : (e k) ∘ σ = k := funext fun a ↦ by simp [e]
      dsimp only [Function.comp_apply]
      rw [hlen', hcomp]⟩
  invFun f :=
    ⟨fun k ↦ f.coeff (k ∘ σ.symm), fun d ↦ by
      let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.arrowCongr σ.symm (Equiv.refl ℤ)
      rw [← e.summable_iff]
      refine (f.summable_weight d).congr fun k ↦ ?_
      have hlen' : latLen (e k) = latLen k := by
        simpa [latLen_def, e] using Equiv.sum_comp σ fun b ↦ (k b).natAbs
      have hcomp : (e k) ∘ σ.symm = k := funext fun a ↦ by simp [e]
      dsimp only [Function.comp_apply]
      rw [hlen', hcomp]⟩
  left_inv f := by ext k; exact congrArg f.coeff (funext fun a ↦ by simp)
  right_inv f := by ext k; exact congrArg f.coeff (funext fun a ↦ by simp)
  map_mul' f g := by
    ext k
    change (f * g).coeff (k ∘ σ) = _
    rw [SmoothTorus.mul_coeff, SmoothTorus.mul_coeff]
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.arrowCongr σ (Equiv.refl ℤ)
    rw [← e.symm.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [moyalPhase_zero_mat, one_mul]
    have hsub : (k - j) ∘ σ = k ∘ σ - j ∘ σ := rfl
    change f.coeff (j ∘ σ) * g.coeff (k ∘ σ - j ∘ σ) =
      f.coeff (j ∘ σ) * g.coeff ((k - j) ∘ σ)
    rw [hsub]
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  map_star' _ := by ext k; rfl

/-- Fourier coefficients of `smoothPermEquiv σ f` are obtained by precomposing with `σ`. -/
@[simp] lemma smoothPermEquiv_coeff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : SmoothTorus n 0) (k : Fin n → ℤ) :
    (smoothPermEquiv σ f).coeff k = f.coeff (k ∘ σ) := rfl

/-- `smoothPermEquiv σ` intertwines `SmoothTorus.deriv a` with `SmoothTorus.deriv (σ a)`. -/
lemma smoothPermEquiv_deriv {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) (f : SmoothTorus n 0) :
    SmoothTorus.deriv (σ a) (smoothPermEquiv σ f) =
      smoothPermEquiv σ (SmoothTorus.deriv a f) := by
  ext k; simp

/-- `smoothPermEquiv σ` preserves the canonical trace `SmoothTorus.tr`. -/
lemma smoothPermEquiv_tr {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : SmoothTorus n 0) :
    SmoothTorus.tr (smoothPermEquiv σ f) = SmoothTorus.tr f := rfl

/-- Existence of a $*$-endomorphism of `TorusModel n 0` permuting the generators by `σ`. -/
lemma exists_torusPermHom {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ φ : TorusModel n 0 →⋆ₐ[ℂ] TorusModel n 0,
      ∀ i : Fin n, φ (torusGen n 0 i : TorusModel n 0) = (torusGen n 0 (σ i) : TorusModel n 0) :=
  torusModel_exists_lift Matrix.isAlternating_zero (fun i ↦ torusGen n 0 (σ i)) fun i j ↦ by
    simpa [torusPhase_zero] using torusGen_twist (Matrix.isAlternating_zero (I := Fin n) (R := ℝ))
      (σ i) (σ j)

/-- Coordinate permutation $*$-automorphism of `TorusModel n 0`. -/
noncomputable def torusPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TorusModel n 0 ≃⋆ₐ[ℂ] TorusModel n 0 :=
  let φ := (exists_torusPermHom σ).choose
  let ψ := (exists_torusPermHom σ.symm).choose
  have hφ := (exists_torusPermHom σ).choose_spec
  have hψ := (exists_torusPermHom σ.symm).choose_spec
  have hleft : ψ.comp φ = StarAlgHom.id ℂ (TorusModel n 0) := torusModel_ext fun i ↦ by
    change ψ (φ (torusGen n 0 i : TorusModel n 0)) = (torusGen n 0 i : TorusModel n 0)
    rw [hφ, hψ, Equiv.symm_apply_apply]
  have hright : φ.comp ψ = StarAlgHom.id ℂ (TorusModel n 0) := torusModel_ext fun i ↦ by
    change φ (ψ (torusGen n 0 i : TorusModel n 0)) = (torusGen n 0 i : TorusModel n 0)
    rw [hψ, hφ, Equiv.apply_symm_apply]
  { toFun := φ
    invFun := ψ
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul φ
    map_add' := map_add φ
    map_smul' := map_smul φ
    map_star' := map_star φ }

/-- Action of `torusPermEquiv σ` on the $i$-th torus generator. -/
lemma torusPermEquiv_gen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    torusPermEquiv σ (torusGen n 0 i : TorusModel n 0) = (torusGen n 0 (σ i) : TorusModel n 0) :=
  (exists_torusPermHom σ).choose_spec i

/-- Action of `torusPermEquiv σ` on the Weyl basis `weylBasis n 0 k`. -/
lemma torusPermEquiv_weylBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n → ℤ) :
    torusPermEquiv σ (weylBasis n 0 k) = weylBasis n 0 (k ∘ σ.symm) := by
  have hS : ∀ S : Finset (Fin n),
      torusPermEquiv σ (weylBasis n 0 fun i ↦ if i ∈ S then k i else 0) =
        weylBasis n 0 fun j ↦ if σ.symm j ∈ S then k (σ.symm j) else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : Fin n ↦ (0 : ℤ)) = 0 := rfl
      simp [h0, weylBasis_zero]
    | @insert a S ha ih =>
      have hl : (fun i : Fin n ↦ if i ∈ insert a S then k i else 0) =
          Pi.single a (k a) + fun i ↦ if i ∈ S then k i else 0 := by
        ext i; simp only [Pi.add_apply, Finset.mem_insert, Pi.single_apply]
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      have hr : (fun j : Fin n ↦ if σ.symm j ∈ insert a S then k (σ.symm j) else 0) =
          Pi.single (σ a) (k a) + fun j ↦ if σ.symm j ∈ S then k (σ.symm j) else 0 := by
        ext j; simp only [Pi.add_apply, Finset.mem_insert, Pi.single_apply]
        by_cases hja : j = σ a
        · subst hja; simp [ha]
        · have hne : σ.symm j ≠ a := fun h ↦ hja (by rw [← h, Equiv.apply_symm_apply])
          simp [hja, hne]
      rw [hl, hr, ← weylBasis_zero_mat_mul, ← weylBasis_zero_mat_mul, map_mul, ih]
      congr 1
      rw [weylBasis_zero_mat_single, weylBasis_zero_mat_single]
      have hu : Unitary.mapStarAlgHom (torusPermEquiv σ).toStarAlgHom (torusGen n 0 a) =
          torusGen n 0 (σ a) := Subtype.ext (torusPermEquiv_gen σ a)
      have hz : Unitary.mapStarAlgHom (torusPermEquiv σ).toStarAlgHom (torusGen n 0 a ^ k a) =
          torusGen n 0 (σ a) ^ k a := by rw [map_zpow, hu]
      exact congrArg Subtype.val hz
  have huniv := hS Finset.univ
  have h1 : (fun i : Fin n ↦ if i ∈ (Finset.univ : Finset (Fin n)) then k i else 0) = k :=
    funext fun _ ↦ by simp
  have h2 : (fun j : Fin n ↦
      if σ.symm j ∈ (Finset.univ : Finset (Fin n)) then k (σ.symm j) else 0) =
      k ∘ σ.symm := funext fun _ ↦ by simp
  rwa [h1, h2] at huniv

/-- `torusPermEquiv σ` intertwines `smoothToTorusModel` with `smoothPermEquiv σ`. -/
lemma torusPermEquiv_smoothToTorusModel {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : SmoothTorus n 0) :
    torusPermEquiv σ (smoothToTorusModel Matrix.isAlternating_zero f) =
      smoothToTorusModel Matrix.isAlternating_zero (smoothPermEquiv σ f) := by
  rw [smoothToTorusModel_apply, smoothToTorusModel_apply]
  have hsum : Summable fun k : Fin n → ℤ ↦ f.coeff k • weylBasis n 0 k :=
    Summable.of_norm ((f.summable_norm_coeff).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n 0 k)))
  have hcont : Continuous (torusPermEquiv σ).toStarAlgHom :=
    continuous_of_starAlgHom (torusPermEquiv σ).toStarAlgHom
  have hmap := (hsum.hasSum.map (torusPermEquiv σ).toStarAlgHom.toAddMonoidHom hcont).tsum_eq.symm
  change (torusPermEquiv σ).toStarAlgHom.toAddMonoidHom (∑' k, f.coeff k • weylBasis n 0 k) = _
  rw [hmap]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.arrowCongr σ (Equiv.refl ℤ)
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change torusPermEquiv σ (f.coeff (k ∘ σ) • weylBasis n 0 (k ∘ σ)) =
    f.coeff (k ∘ σ) • weylBasis n 0 k
  rw [map_smul, torusPermEquiv_weylBasis]
  have hcomp : (k ∘ σ) ∘ σ.symm = k := funext fun a ↦ by simp
  rw [hcomp]

/-- Inversion sign of a permutation `σ` restricted to a subset `s ⊆ Fin n`. -/
def permFinsetSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- `permFinsetSign σ` on the empty set equals $1$. -/
@[simp] lemma permFinsetSign_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permFinsetSign σ ∅ = 1 := by
  simp [permFinsetSign]

/-- `permFinsetSign σ` on a singleton equals $1$. -/
lemma permFinsetSign_singleton {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    permFinsetSign σ {a} = 1 := by
  have hempty : (({a} : Finset (Fin n)) ×ˢ {a}).filter
      (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_singleton] at hp
    rw [hp.1, hp.2]; simp
  rw [permFinsetSign, hempty, Finset.card_empty, pow_zero]

/-- `permFinsetSign σ s` takes values in $\{1, -1\}$. -/
lemma permFinsetSign_eq_one_or_neg_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    permFinsetSign σ s = 1 ∨ permFinsetSign σ s = -1 :=
  neg_one_pow_eq_or ℂ _

/-- Disjoint-union cocycle identity relating `permFinsetSign` and `extSign`. -/
lemma permFinsetSign_union {n : ℕ} (σ : Equiv.Perm (Fin n)) {s t : Finset (Fin n)}
    (hst : Disjoint s t) :
    permFinsetSign σ (s ∪ t) * extSign s t =
      permFinsetSign σ s * permFinsetSign σ t *
        extSign (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
  let P : Fin n × Fin n → Prop := fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  have hsplit : ((s ∪ t) ×ˢ (s ∪ t)).filter P =
      ((s ×ˢ s).filter P ∪ (t ×ˢ t).filter P) ∪
        ((s ×ˢ t).filter P ∪ (t ×ˢ s).filter P) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product]
    tauto
  have hdisj_st : Disjoint ((s ×ˢ s).filter P) ((t ×ˢ t).filter P) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      Finset.disjoint_left.mp hst (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hdisj_cr : Disjoint ((s ×ˢ t).filter P) ((t ×ˢ s).filter P) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      Finset.disjoint_left.mp hst (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hdisj_all : Disjoint ((s ×ˢ s).filter P ∪ (t ×ˢ t).filter P)
      ((s ×ˢ t).filter P ∪ (t ×ˢ s).filter P) := by
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at h1 h2
    rcases h1 with ⟨⟨hs1, hs2⟩, _⟩ | ⟨⟨ht1, ht2⟩, _⟩ <;>
      rcases h2 with ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩
    · exact Finset.disjoint_left.mp hst hs2 hb
    · exact Finset.disjoint_left.mp hst hs1 ha
    · exact Finset.disjoint_left.mp hst ha ht1
    · exact Finset.disjoint_left.mp hst hb ht2
  have hcard_u : (((s ∪ t) ×ˢ (s ∪ t)).filter P).card =
      ((s ×ˢ s).filter P).card + ((t ×ˢ t).filter P).card +
        ((s ×ˢ t).filter P).card + ((t ×ˢ s).filter P).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj_all,
      Finset.card_union_of_disjoint hdisj_st, Finset.card_union_of_disjoint hdisj_cr]
    omega
  have hswap_ts : ((t ×ˢ s).filter P).card =
      ((s ×ˢ t).filter fun p ↦ p.2 < p.1 ∧ σ p.1 < σ p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, P] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [P, hq.1.1, hq.1.2, hq.2], rfl⟩
  have hmap_st : (((s.map σ.toEmbedding) ×ˢ (t.map σ.toEmbedding)).filter fun p ↦ p.2 < p.1).card =
      ((s ×ˢ t).filter fun p ↦ σ p.2 < σ p.1).card := by
    refine (Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun q hq ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨Finset.mem_map_of_mem _ hp.1.1, Finset.mem_map_of_mem _ hp.1.2⟩, hp.2⟩
    · exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
        Equiv.coe_toEmbedding] at hq
      obtain ⟨⟨⟨a, ha, haq⟩, ⟨b, hb, hbq⟩⟩, hlt⟩ := hq
      exact ⟨(a, b), by simp [ha, hb, haq, hbq, hlt], Prod.ext haq hbq⟩
  have hpart1 : ((s ×ˢ t).filter fun p ↦ p.2 < p.1).card =
      ((s ×ˢ t).filter fun p ↦ p.2 < p.1 ∧ σ p.1 < σ p.2).card +
      ((s ×ˢ t).filter fun p ↦ p.2 < p.1 ∧ σ p.2 < σ p.1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product]
      refine ⟨fun ⟨hab, hlt⟩ ↦ ?_,
        fun h ↦ by rcases h with ⟨hab, hlt, _⟩ | ⟨hab, hlt, _⟩ <;> exact ⟨hab, hlt⟩⟩
      have hne : σ a ≠ σ b := fun h ↦ (ne_of_gt hlt) (σ.injective h)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨hab, hlt, h1⟩
      · exact Or.inr ⟨hab, hlt, h2⟩
    · refine Finset.disjoint_left.mpr fun p h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hpart2 : ((s ×ˢ t).filter fun p ↦ σ p.2 < σ p.1).card =
      ((s ×ˢ t).filter P).card +
      ((s ×ˢ t).filter fun p ↦ p.2 < p.1 ∧ σ p.2 < σ p.1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, P]
      refine ⟨fun ⟨hab, hlt⟩ ↦ ?_,
        fun h ↦ by rcases h with ⟨hab, _, hlt⟩ | ⟨hab, _, hlt⟩ <;> exact ⟨hab, hlt⟩⟩
      have hne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hst hab.1 (h ▸ hab.2)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨hab, h1, hlt⟩
      · exact Or.inr ⟨hab, h2, hlt⟩
    · refine Finset.disjoint_left.mpr fun p h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  let N := ((s ×ˢ t).filter fun p ↦ p.2 < p.1 ∧ σ p.1 < σ p.2).card
  have hsum : (((s ∪ t) ×ˢ (s ∪ t)).filter P).card + ((s ×ˢ t).filter fun p ↦ p.2 < p.1).card =
      ((s ×ˢ s).filter P).card + ((t ×ˢ t).filter P).card +
        (((s.map σ.toEmbedding) ×ˢ (t.map σ.toEmbedding)).filter fun p ↦ p.2 < p.1).card +
        2 * N := by
    rw [hcard_u, hswap_ts, hmap_st, hpart1, hpart2]; dsimp only [N]; omega
  dsimp only [P] at hsum
  rw [permFinsetSign, permFinsetSign, permFinsetSign, extSign_def, extSign_def,
    ← pow_add, hsum, pow_add, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Equivariance of `SmoothTraceAlg.chernChar` under any permutation of derivations. -/
theorem SmoothTraceAlg.chernChar_perm {n : ℕ} {E₁ E₂ : Type*} [Ring E₁] [Algebra ℂ E₁]
    [Ring E₂] [Algebra ℂ E₂] (S₁ : SmoothTraceAlg n E₁) (S₂ : SmoothTraceAlg n E₂)
    (σ : Equiv.Perm (Fin n)) (φ : E₁ →ₐ[ℂ] E₂)
    (hd : ∀ a x, S₂.deriv (σ a) (φ x) = φ (S₁.deriv a x))
    (htr : ∀ x, S₂.tr (φ x) = S₁.tr x) (p : E₁) (u : Finset (Fin n)) :
    S₂.chernChar (φ p) u =
      permFinsetSign σ (u.map σ.symm.toEmbedding) * S₁.chernChar p (u.map σ.symm.toEmbedding) := by
  let Φ : DiffForm n E₁ → DiffForm n E₂ := fun α v ↦
    permFinsetSign σ (v.map σ.symm.toEmbedding) • φ (α (v.map σ.symm.toEmbedding))
  have hmap_symm : ∀ v : Finset (Fin n),
      (v.map σ.symm.toEmbedding).map σ.toEmbedding = v := fun v ↦ by
    ext x; simp
  have hof0 : Φ (formOf0 p) = formOf0 (φ p) := by
    funext v
    simp only [Φ, formOf0_apply]
    by_cases hv : v = ∅
    · subst hv; simp
    · have hv' : v.map σ.symm.toEmbedding ≠ ∅ := by simp [hv]
      simp [hv, hv']
  have hmul : ∀ α β : DiffForm n E₁, Φ (formMul α β) = formMul (Φ α) (Φ β) := fun α β ↦ by
    funext v
    simp only [Φ, formMul_apply, map_sum, map_smul, map_mul, Finset.smul_sum]
    refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) (fun s hs ↦ ?_)
      (fun s₁ _ s₂ _ h ↦ ?_) (fun r hr ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_powerset] at hs ⊢
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      have hmem := hs ha
      simpa using hmem
    · have h' := congrArg (fun w : Finset (Fin n) ↦ w.map σ.symm.toEmbedding) h
      simpa [Finset.map_map] using h'
    · rw [Finset.mem_powerset] at hr
      refine ⟨r.map σ.symm.toEmbedding, Finset.mem_powerset.mpr ?_, hmap_symm r⟩
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_map_of_mem _ (hr hx)
    · rw [Finset.mem_powerset] at hs
      let t := (v.map σ.symm.toEmbedding) \ s
      have hdisj : Disjoint s t := Finset.disjoint_sdiff
      have hunion : s ∪ t = v.map σ.symm.toEmbedding := Finset.union_sdiff_of_subset hs
      have hs_back : (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by ext a; simp
      have ht_eq : (v \ s.map σ.toEmbedding).map σ.symm.toEmbedding = t := by
        ext a; simp only [t, Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, ⟨hxv, hxns⟩, rfl⟩
          exact ⟨⟨x, hxv, rfl⟩, fun ha ↦ hxns ⟨σ.symm x, ha, by simp⟩⟩
        · rintro ⟨⟨x, hxv, hxa⟩, hans⟩
          refine ⟨x, ⟨hxv, fun hx ↦ ?_⟩, hxa⟩
          obtain ⟨b, hbs, hbx⟩ := hx
          have hba : b = a := by rw [← hxa, ← hbx]; simp
          exact hans (hba ▸ hbs)
      have ht_map : t.map σ.toEmbedding = v \ s.map σ.toEmbedding := by
        rw [← ht_eq, hmap_symm]
      have hsign := permFinsetSign_union σ hdisj
      rw [hunion, ht_map] at hsign
      rw [hs_back, ht_eq]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hsign]
      congr 1; ring
  have hpow : ∀ (α : DiffForm n E₁) (k : ℕ), Φ (formPow α k) = formPow (Φ α) k := fun α k ↦ by
    induction k with
    | zero =>
      funext v
      simp only [Φ, formPow_zero, formOne_def, formOf0_apply]
      by_cases hv : v = ∅
      · subst hv; simp
      · have hv' : v.map σ.symm.toEmbedding ≠ ∅ := by simp [hv]
        simp [hv, hv']
    | succ k ih => rw [formPow_succ, formPow_succ, hmul, ih]
  have hdiff : ∀ α : DiffForm n E₁, Φ (S₁.formDiff α) = S₂.formDiff (Φ α) := fun α ↦ by
    funext v
    simp only [Φ, SmoothTraceAlg.formDiff_apply, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_bij (fun a _ ↦ σ a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun b hb ↦ ⟨σ.symm b, Finset.mem_map_of_mem _ hb, by simp⟩) (fun a ha ↦ ?_)
    · obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp ha
      rw [← hba]; simpa using hb
    · let s := (v.map σ.symm.toEmbedding).erase a
      have ha_ns : a ∉ s := Finset.notMem_erase a _
      have hunion : ({a} : Finset (Fin n)) ∪ s = v.map σ.symm.toEmbedding := by
        simp [s, Finset.insert_erase ha]
      have hs_eq : (v.erase (σ a)).map σ.symm.toEmbedding = s := by
        ext c; simp only [s, Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, ⟨hxne, hxv⟩, rfl⟩
          exact ⟨fun h ↦ hxne (by rw [← h, Equiv.apply_symm_apply]), ⟨x, hxv, rfl⟩⟩
        · rintro ⟨hca, ⟨x, hxv, rfl⟩⟩
          exact ⟨x, ⟨fun h ↦ hca (by rw [h]; simp), hxv⟩, rfl⟩
      have hs_map : s.map σ.toEmbedding = v.erase (σ a) := by rw [← hs_eq, hmap_symm]
      have hsign := permFinsetSign_union σ (Finset.disjoint_singleton_left.mpr ha_ns)
      rw [hunion, permFinsetSign_singleton, one_mul, Finset.map_singleton, hs_map,
        extSign_singleton_left, extSign_singleton_left] at hsign
      dsimp only [Equiv.coe_toEmbedding] at hsign
      rw [hs_eq, ← hd a, smul_smul, smul_smul]
      change (permFinsetSign σ (v.map σ.symm.toEmbedding) *
          (-1 : ℂ) ^ {x ∈ s | x < a}.card) • _ =
        ((-1 : ℂ) ^ {x ∈ v.erase (σ a) | x < σ a}.card * permFinsetSign σ s) • _
      rw [hsign, mul_comm]
  have hdeg : ∀ r : ℕ, S₂.chernDeg r (φ p) u =
      permFinsetSign σ (u.map σ.symm.toEmbedding) * S₁.chernDeg r p (u.map σ.symm.toEmbedding) :=
    fun r ↦ by
      have hform : Φ (formMul (formOf0 p) (formPow (S₁.formDiff (formOf0 p)) (2 * r))) =
          formMul (formOf0 (φ p)) (formPow (S₂.formDiff (formOf0 (φ p))) (2 * r)) := by
        rw [hmul, hof0, hpow, hdiff, hof0]
      simp only [SmoothTraceAlg.chernDeg_def, Pi.smul_apply, smul_eq_mul,
        SmoothTraceAlg.formTr_apply]
      rw [← hform]
      simp only [Φ, map_smul, htr, smul_eq_mul]
      ring
  simp only [SmoothTraceAlg.chernChar_def, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ hdeg r

private noncomputable def matrixMapAlgHom {m : ℕ} {E₁ E₂ : Type*} [Ring E₁] [Algebra ℂ E₁]
    [Ring E₂] [Algebra ℂ E₂] (φ : E₁ →ₐ[ℂ] E₂) :
    Matrix (Fin m) (Fin m) E₁ →ₐ[ℂ] Matrix (Fin m) (Fin m) E₂ where
  toFun X := X.map φ
  map_one' := by ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  map_mul' X Y := by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' X Y := by ext i j; simp
  commutes' c := by
    ext i j
    simp only [Matrix.map_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_ite, smul_zero]
    split_ifs <;> simp

/-- Coordinate permutation equivariance of `torusChernHom` on `TorusModel n 0`. -/
theorem torusChernHom_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : StarProjection.OrderedK0 (TorusModel n 0)) (u : Finset (Fin n)) :
    torusChernHom Matrix.isAlternating_zero
        (StarProjection.OrderedK0.map (torusPermEquiv σ).toStarAlgHom x) u =
      permFinsetSign σ (u.map σ.symm.toEmbedding) *
        torusChernHom Matrix.isAlternating_zero x (u.map σ.symm.toEmbedding) := by
  let f₁ : StarProjection.OrderedK0 (TorusModel n 0) →+ ℂ :=
    { toFun := fun g ↦ torusChernHom Matrix.isAlternating_zero
        (StarProjection.OrderedK0.map (torusPermEquiv σ).toStarAlgHom g) u
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  let f₂ : StarProjection.OrderedK0 (TorusModel n 0) →+ ℂ :=
    { toFun := fun g ↦ permFinsetSign σ (u.map σ.symm.toEmbedding) *
        torusChernHom Matrix.isAlternating_zero g (u.map σ.symm.toEmbedding)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [mul_add] }
  change f₁ x = f₂ x
  refine DFunLike.congr_fun (StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z) x
  obtain ⟨Q, hQ, hst⟩ := exists_smoothLift_stablyEquiv Matrix.isAlternating_zero P
  have hk0 : StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P) =
      StarProjection.k0OfProj (Q.map (smoothToTorusModel Matrix.isAlternating_zero))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel Matrix.isAlternating_zero) hQ) := by
    rw [StarProjection.k0OfProj_def]
    exact congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr hst)
  rw [hk0]
  dsimp only [f₁, f₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [StarProjection.OrderedK0.map_k0OfProj,
    torusChernHom_smoothProj Matrix.isAlternating_zero Q hQ]
  have hQ' : IsStarProjection (Q.map (smoothPermEquiv σ)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (smoothPermEquiv σ).toStarAlgHom hQ
  have hcomm : (Q.map (smoothToTorusModel Matrix.isAlternating_zero)).map
        (torusPermEquiv σ).toStarAlgHom =
      (Q.map (smoothPermEquiv σ)).map (smoothToTorusModel Matrix.isAlternating_zero) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply]
    exact torusPermEquiv_smoothToTorusModel σ (Q i j)
  rw [k0OfProj_eq_of_eq _
      (StarProjection.MatrixProjection.isStarProjection_map_matrix
        (smoothToTorusModel Matrix.isAlternating_zero) hQ') hcomm,
    torusChernHom_smoothProj Matrix.isAlternating_zero _ hQ']
  exact ((SmoothTorus.smoothTraceAlg n 0).matrix P.size).chernChar_perm
    ((SmoothTorus.smoothTraceAlg n 0).matrix P.size) σ
    (matrixMapAlgHom (smoothPermEquiv σ).toStarAlgHom.toAlgHom)
    (fun a X ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [matrixMapAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.map_apply, SmoothTraceAlg.matrix_deriv_apply,
        SmoothTorus.smoothTraceAlg_deriv]
      exact smoothPermEquiv_deriv σ a (X i j))
    (fun X ↦ by
      simp only [matrixMapAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.map_apply, SmoothTraceAlg.matrix_tr_apply, SmoothTorus.smoothTraceAlg_tr]
      refine Finset.sum_congr rfl fun i _ ↦ smoothPermEquiv_tr σ (X i i)) Q u

/-- Left coordinate embedding `SmoothTorus n₁ 0 →⋆ₐ[ℂ] SmoothTorus (n₁ + n₂) 0`. -/
noncomputable def smoothEmbedLeft (n₁ n₂ : ℕ) :
    SmoothTorus n₁ 0 →⋆ₐ[ℂ] SmoothTorus (n₁ + n₂) 0 where
  toFun f :=
    ⟨fun k ↦ if ∀ b : Fin n₂, k (Fin.natAdd n₁ b) = 0 then
        f.coeff (fun a ↦ k (Fin.castAdd n₂ a)) else 0, fun d ↦ by
      let ι : (Fin n₁ → ℤ) → (Fin (n₁ + n₂) → ℤ) := fun k₁ ↦ Fin.append k₁ 0
      have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ funext fun a ↦ by
        simpa [ι, Fin.append_left] using congrFun h (Fin.castAdd n₂ a)
      have hsupp : ∀ k ∉ Set.range ι,
          (1 + (latLen k : ℝ)) ^ d *
            ‖if ∀ b : Fin n₂, k (Fin.natAdd n₁ b) = 0 then
              f.coeff (fun a ↦ k (Fin.castAdd n₂ a)) else 0‖ = 0 := fun k hnot ↦ by
        have hnz : ¬ ∀ b : Fin n₂, k (Fin.natAdd n₁ b) = 0 := fun hall ↦ hnot
          ⟨fun a ↦ k (Fin.castAdd n₂ a), funext fun i ↦ by
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
            · simp [ι, Fin.append_left]
            · simp [ι, Fin.append_right, hall b]⟩
        simp [hnz]
      rw [← Function.Injective.summable_iff hι_inj hsupp]
      refine (f.summable_weight d).congr fun k₁ ↦ ?_
      have hlen : latLen (ι k₁) = latLen k₁ := by
        simp [latLen_def, Fin.sum_univ_add, ι, Fin.append_left, Fin.append_right]
      have hzero : ∀ b : Fin n₂, ι k₁ (Fin.natAdd n₁ b) = 0 := fun b ↦ by
        simp [ι, Fin.append_right]
      have hleft : (fun a ↦ ι k₁ (Fin.castAdd n₂ a)) = k₁ := funext fun a ↦ by
        simp [ι, Fin.append_left]
      simp [hlen, hzero, hleft]⟩
  map_one' := by
    ext k
    simp only [SmoothTorus.one_coeff]
    by_cases hk : k = 0
    · subst hk; simp; rfl
    · simp only [hk, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; exact hk (funext fun i ↦ Fin.addCases (congrFun h2) h1 i)
      · rfl
      · rfl
  map_mul' f g := by
    ext k
    change (if ∀ b, k (Fin.natAdd n₁ b) = 0 then (f * g).coeff (fun a ↦ k (Fin.castAdd n₂ a))
      else 0) = _
    rw [SmoothTorus.mul_coeff]
    split_ifs with hk
    · rw [SmoothTorus.mul_coeff]
      let ι : (Fin n₁ → ℤ) → (Fin (n₁ + n₂) → ℤ) := fun j₁ ↦ Fin.append j₁ 0
      have hι_inj : Function.Injective ι := fun j₁ j₂ h ↦ funext fun a ↦ by
        simpa [ι, Fin.append_left] using congrFun h (Fin.castAdd n₂ a)
      have hsupp : Function.support (fun j : Fin (n₁ + n₂) → ℤ ↦
          moyalPhase 0 j (k - j) *
            (if ∀ b, j (Fin.natAdd n₁ b) = 0 then f.coeff (fun a ↦ j (Fin.castAdd n₂ a)) else 0) *
            (if ∀ b, (k - j) (Fin.natAdd n₁ b) = 0 then
              g.coeff (fun a ↦ (k - j) (Fin.castAdd n₂ a)) else 0)) ⊆ Set.range ι := fun j hj ↦ by
        by_contra hnot
        have hnz : ¬ ∀ b : Fin n₂, j (Fin.natAdd n₁ b) = 0 := fun hall ↦ hnot
          ⟨fun a ↦ j (Fin.castAdd n₂ a), funext fun i ↦ by
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
            · simp [ι, Fin.append_left]
            · simp [ι, Fin.append_right, hall b]⟩
        exact hj (by simp [hnz])
      rw [← Function.Injective.tsum_eq hι_inj hsupp]
      refine tsum_congr fun j₁ ↦ ?_
      have hj0 : ∀ b : Fin n₂, ι j₁ (Fin.natAdd n₁ b) = 0 := fun b ↦ by simp [ι, Fin.append_right]
      have hkj0 : ∀ b : Fin n₂, (k - ι j₁) (Fin.natAdd n₁ b) = 0 := fun b ↦ by
        simp [Pi.sub_apply, hk b, hj0 b]
      have hjL : (fun a ↦ ι j₁ (Fin.castAdd n₂ a)) = j₁ := funext fun a ↦ by
        simp [ι, Fin.append_left]
      have hkjL : (fun a ↦ (k - ι j₁) (Fin.castAdd n₂ a)) =
          (fun a ↦ k (Fin.castAdd n₂ a)) - j₁ := funext fun a ↦ by
        simp [Pi.sub_apply, ι, Fin.append_left]
      simp only [moyalPhase_zero_mat, one_mul, hj0, hkj0, implies_true, ↓reduceIte, hjL, hkjL]
    · have hz : ∀ j : Fin (n₁ + n₂) → ℤ,
          moyalPhase 0 j (k - j) *
            (if ∀ b, j (Fin.natAdd n₁ b) = 0 then f.coeff (fun a ↦ j (Fin.castAdd n₂ a)) else 0) *
            (if ∀ b, (k - j) (Fin.natAdd n₁ b) = 0 then
              g.coeff (fun a ↦ (k - j) (Fin.castAdd n₂ a)) else 0) = 0 := fun j ↦ by
        by_cases hj : ∀ b : Fin n₂, j (Fin.natAdd n₁ b) = 0
        · have hkj : ¬ ∀ b : Fin n₂, (k - j) (Fin.natAdd n₁ b) = 0 := fun hall ↦ hk fun b ↦ by
            have hb : k (Fin.natAdd n₁ b) - j (Fin.natAdd n₁ b) = 0 := hall b
            rw [hj b, sub_zero] at hb; exact hb
          simp only [hkj, ↓reduceIte, mul_zero]
        · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
      change 0 = ∑' j, _
      simp_rw [hz]
      exact tsum_zero.symm
  map_zero' := by ext k; simp
  map_add' f g := by
    ext k
    change (if ∀ b, k (Fin.natAdd n₁ b) = 0 then
        f.coeff (fun a ↦ k (Fin.castAdd n₂ a)) + g.coeff (fun a ↦ k (Fin.castAdd n₂ a))
      else 0) =
      (if ∀ b, k (Fin.natAdd n₁ b) = 0 then f.coeff (fun a ↦ k (Fin.castAdd n₂ a)) else 0) +
      (if ∀ b, k (Fin.natAdd n₁ b) = 0 then g.coeff (fun a ↦ k (Fin.castAdd n₂ a)) else 0)
    split_ifs <;> simp
  commutes' c := by
    ext k
    change (if ∀ b, k (Fin.natAdd n₁ b) = 0 then
        (algebraMap ℂ (SmoothTorus n₁ 0) c).coeff (fun a ↦ k (Fin.castAdd n₂ a)) else 0) = _
    simp only [SmoothTorus.algebraMap_coeff]
    by_cases hk : k = 0
    · subst hk; have hz : (fun _ : Fin n₁ ↦ (0 : ℤ)) = 0 := rfl; simp [hz]
    · simp only [hk, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; exact hk (funext fun i ↦ Fin.addCases (congrFun h2) h1 i)
      · rfl
      · rfl
  map_star' f := by
    ext k
    change (if ∀ b, k (Fin.natAdd n₁ b) = 0 then star (f.coeff (-(fun a ↦ k (Fin.castAdd n₂ a))))
      else 0) = star (if ∀ b, (-k) (Fin.natAdd n₁ b) = 0 then
        f.coeff (fun a ↦ (-k) (Fin.castAdd n₂ a)) else 0)
    have hiff : (∀ b : Fin n₂, (-k) (Fin.natAdd n₁ b) = 0) ↔
        (∀ b : Fin n₂, k (Fin.natAdd n₁ b) = 0) := by
      simp [Pi.neg_apply]
    simp only [hiff]
    split_ifs <;> simp; rfl

/-- Fourier coefficients of `smoothEmbedLeft n₁ n₂ f`. -/
@[simp] lemma smoothEmbedLeft_coeff {n₁ n₂ : ℕ} (f : SmoothTorus n₁ 0)
    (k : Fin (n₁ + n₂) → ℤ) :
    (smoothEmbedLeft n₁ n₂ f).coeff k =
      if ∀ b : Fin n₂, k (Fin.natAdd n₁ b) = 0 then
        f.coeff (fun a ↦ k (Fin.castAdd n₂ a)) else 0 := rfl

/-- `smoothEmbedLeft n₁ n₂` intertwines `SmoothTorus.deriv` on the first $n_1$ coordinates. -/
lemma smoothEmbedLeft_deriv_castAdd {n₁ n₂ : ℕ} (a : Fin n₁) (f : SmoothTorus n₁ 0) :
    SmoothTorus.deriv (Fin.castAdd n₂ a) (smoothEmbedLeft n₁ n₂ f) =
      smoothEmbedLeft n₁ n₂ (SmoothTorus.deriv a f) := by
  ext k; simp only [SmoothTorus.deriv_coeff, smoothEmbedLeft_coeff]; split_ifs <;> simp

/-- `SmoothTorus.deriv` along the last $n_2$ coordinates vanishes on `smoothEmbedLeft n₁ n₂ f`. -/
lemma smoothEmbedLeft_deriv_natAdd {n₁ n₂ : ℕ} (b : Fin n₂) (f : SmoothTorus n₁ 0) :
    SmoothTorus.deriv (Fin.natAdd n₁ b) (smoothEmbedLeft n₁ n₂ f) = 0 := by
  ext k; simp only [SmoothTorus.deriv_coeff, smoothEmbedLeft_coeff, SmoothTorus.zero_coeff]
  split_ifs with h
  · simp [h b]
  · simp

/-- Right coordinate embedding `SmoothTorus n₂ 0 →⋆ₐ[ℂ] SmoothTorus (n₁ + n₂) 0`. -/
noncomputable def smoothEmbedRight (n₁ n₂ : ℕ) :
    SmoothTorus n₂ 0 →⋆ₐ[ℂ] SmoothTorus (n₁ + n₂) 0 where
  toFun g :=
    ⟨fun k ↦ if ∀ a : Fin n₁, k (Fin.castAdd n₂ a) = 0 then
        g.coeff (fun b ↦ k (Fin.natAdd n₁ b)) else 0, fun d ↦ by
      let ι : (Fin n₂ → ℤ) → (Fin (n₁ + n₂) → ℤ) := fun k₂ ↦ Fin.append 0 k₂
      have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ funext fun b ↦ by
        simpa [ι, Fin.append_right] using congrFun h (Fin.natAdd n₁ b)
      have hsupp : ∀ k ∉ Set.range ι,
          (1 + (latLen k : ℝ)) ^ d *
            ‖if ∀ a : Fin n₁, k (Fin.castAdd n₂ a) = 0 then
              g.coeff (fun b ↦ k (Fin.natAdd n₁ b)) else 0‖ = 0 := fun k hnot ↦ by
        have hnz : ¬ ∀ a : Fin n₁, k (Fin.castAdd n₂ a) = 0 := fun hall ↦ hnot
          ⟨fun b ↦ k (Fin.natAdd n₁ b), funext fun i ↦ by
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
            · simp [ι, Fin.append_left, hall a]
            · simp [ι, Fin.append_right]⟩
        simp [hnz]
      rw [← Function.Injective.summable_iff hι_inj hsupp]
      refine (g.summable_weight d).congr fun k₂ ↦ ?_
      have hlen : latLen (ι k₂) = latLen k₂ := by
        simp [latLen_def, Fin.sum_univ_add, ι, Fin.append_left, Fin.append_right]
      have hzero : ∀ a : Fin n₁, ι k₂ (Fin.castAdd n₂ a) = 0 := fun a ↦ by
        simp [ι, Fin.append_left]
      have hright : (fun b ↦ ι k₂ (Fin.natAdd n₁ b)) = k₂ := funext fun b ↦ by
        simp [ι, Fin.append_right]
      simp [hlen, hzero, hright]⟩
  map_one' := by
    ext k
    simp only [SmoothTorus.one_coeff]
    by_cases hk : k = 0
    · subst hk; simp; rfl
    · simp only [hk, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; exact hk (funext fun i ↦ Fin.addCases h1 (congrFun h2) i)
      · rfl
      · rfl
  map_mul' f g := by
    ext k
    change (if ∀ a, k (Fin.castAdd n₂ a) = 0 then (f * g).coeff (fun b ↦ k (Fin.natAdd n₁ b))
      else 0) = _
    rw [SmoothTorus.mul_coeff]
    split_ifs with hk
    · rw [SmoothTorus.mul_coeff]
      let ι : (Fin n₂ → ℤ) → (Fin (n₁ + n₂) → ℤ) := fun j₂ ↦ Fin.append 0 j₂
      have hι_inj : Function.Injective ι := fun j₁ j₂ h ↦ funext fun b ↦ by
        simpa [ι, Fin.append_right] using congrFun h (Fin.natAdd n₁ b)
      have hsupp : Function.support (fun j : Fin (n₁ + n₂) → ℤ ↦
          moyalPhase 0 j (k - j) *
            (if ∀ a, j (Fin.castAdd n₂ a) = 0 then f.coeff (fun b ↦ j (Fin.natAdd n₁ b)) else 0) *
            (if ∀ a, (k - j) (Fin.castAdd n₂ a) = 0 then
              g.coeff (fun b ↦ (k - j) (Fin.natAdd n₁ b)) else 0)) ⊆ Set.range ι := fun j hj ↦ by
        by_contra hnot
        have hnz : ¬ ∀ a : Fin n₁, j (Fin.castAdd n₂ a) = 0 := fun hall ↦ hnot
          ⟨fun b ↦ j (Fin.natAdd n₁ b), funext fun i ↦ by
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
            · simp [ι, Fin.append_left, hall a]
            · simp [ι, Fin.append_right]⟩
        exact hj (by simp [hnz])
      rw [← Function.Injective.tsum_eq hι_inj hsupp]
      refine tsum_congr fun j₂ ↦ ?_
      have hj0 : ∀ a : Fin n₁, ι j₂ (Fin.castAdd n₂ a) = 0 := fun a ↦ by simp [ι, Fin.append_left]
      have hkj0 : ∀ a : Fin n₁, (k - ι j₂) (Fin.castAdd n₂ a) = 0 := fun a ↦ by
        simp [Pi.sub_apply, hk a, hj0 a]
      have hjR : (fun b ↦ ι j₂ (Fin.natAdd n₁ b)) = j₂ := funext fun b ↦ by
        simp [ι, Fin.append_right]
      have hkjR : (fun b ↦ (k - ι j₂) (Fin.natAdd n₁ b)) =
          (fun b ↦ k (Fin.natAdd n₁ b)) - j₂ := funext fun b ↦ by
        simp [Pi.sub_apply, ι, Fin.append_right]
      simp only [moyalPhase_zero_mat, one_mul, hj0, hkj0, implies_true, ↓reduceIte, hjR, hkjR]
    · have hz : ∀ j : Fin (n₁ + n₂) → ℤ,
          moyalPhase 0 j (k - j) *
            (if ∀ a, j (Fin.castAdd n₂ a) = 0 then f.coeff (fun b ↦ j (Fin.natAdd n₁ b)) else 0) *
            (if ∀ a, (k - j) (Fin.castAdd n₂ a) = 0 then
              g.coeff (fun b ↦ (k - j) (Fin.natAdd n₁ b)) else 0) = 0 := fun j ↦ by
        by_cases hj : ∀ a : Fin n₁, j (Fin.castAdd n₂ a) = 0
        · have hkj : ¬ ∀ a : Fin n₁, (k - j) (Fin.castAdd n₂ a) = 0 := fun hall ↦ hk fun a ↦ by
            have ha : k (Fin.castAdd n₂ a) - j (Fin.castAdd n₂ a) = 0 := hall a
            rw [hj a, sub_zero] at ha; exact ha
          simp only [hkj, ↓reduceIte, mul_zero]
        · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
      change 0 = ∑' j, _
      simp_rw [hz]
      exact tsum_zero.symm
  map_zero' := by ext k; simp
  map_add' f g := by
    ext k
    change (if ∀ a, k (Fin.castAdd n₂ a) = 0 then
        f.coeff (fun b ↦ k (Fin.natAdd n₁ b)) + g.coeff (fun b ↦ k (Fin.natAdd n₁ b))
      else 0) =
      (if ∀ a, k (Fin.castAdd n₂ a) = 0 then f.coeff (fun b ↦ k (Fin.natAdd n₁ b)) else 0) +
      (if ∀ a, k (Fin.castAdd n₂ a) = 0 then g.coeff (fun b ↦ k (Fin.natAdd n₁ b)) else 0)
    split_ifs <;> simp
  commutes' c := by
    ext k
    change (if ∀ a, k (Fin.castAdd n₂ a) = 0 then
        (algebraMap ℂ (SmoothTorus n₂ 0) c).coeff (fun b ↦ k (Fin.natAdd n₁ b)) else 0) = _
    simp only [SmoothTorus.algebraMap_coeff]
    by_cases hk : k = 0
    · subst hk; have hz : (fun _ : Fin n₂ ↦ (0 : ℤ)) = 0 := rfl; simp [hz]
    · simp only [hk, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; exact hk (funext fun i ↦ Fin.addCases h1 (congrFun h2) i)
      · rfl
      · rfl
  map_star' f := by
    ext k
    change (if ∀ a, k (Fin.castAdd n₂ a) = 0 then star (f.coeff (-(fun b ↦ k (Fin.natAdd n₁ b))))
      else 0) = star (if ∀ a, (-k) (Fin.castAdd n₂ a) = 0 then
        f.coeff (fun b ↦ (-k) (Fin.natAdd n₁ b)) else 0)
    have hiff : (∀ a : Fin n₁, (-k) (Fin.castAdd n₂ a) = 0) ↔
        (∀ a : Fin n₁, k (Fin.castAdd n₂ a) = 0) := by
      simp [Pi.neg_apply]
    simp only [hiff]
    split_ifs <;> simp; rfl

/-- Fourier coefficients of `smoothEmbedRight n₁ n₂ g`. -/
@[simp] lemma smoothEmbedRight_coeff {n₁ n₂ : ℕ} (g : SmoothTorus n₂ 0)
    (k : Fin (n₁ + n₂) → ℤ) :
    (smoothEmbedRight n₁ n₂ g).coeff k =
      if ∀ a : Fin n₁, k (Fin.castAdd n₂ a) = 0 then
        g.coeff (fun b ↦ k (Fin.natAdd n₁ b)) else 0 := rfl

/-- `SmoothTorus.deriv` along the first $n_1$ coordinates vanishes on `smoothEmbedRight n₁ n₂ g`. -/
lemma smoothEmbedRight_deriv_castAdd {n₁ n₂ : ℕ} (a : Fin n₁) (g : SmoothTorus n₂ 0) :
    SmoothTorus.deriv (Fin.castAdd n₂ a) (smoothEmbedRight n₁ n₂ g) = 0 := by
  ext k; simp only [SmoothTorus.deriv_coeff, smoothEmbedRight_coeff, SmoothTorus.zero_coeff]
  split_ifs with h
  · simp [h a]
  · simp

/-- `smoothEmbedRight n₁ n₂` intertwines `SmoothTorus.deriv` on the last $n_2$ coordinates. -/
lemma smoothEmbedRight_deriv_natAdd {n₁ n₂ : ℕ} (b : Fin n₂) (g : SmoothTorus n₂ 0) :
    SmoothTorus.deriv (Fin.natAdd n₁ b) (smoothEmbedRight n₁ n₂ g) =
      smoothEmbedRight n₁ n₂ (SmoothTorus.deriv b g) := by
  ext k; simp only [SmoothTorus.deriv_coeff, smoothEmbedRight_coeff]; split_ifs <;> simp

/-- Multiplication on `SmoothTorus n 0` is commutative. -/
lemma smoothTorus_zero_mul_comm {n : ℕ} (f g : SmoothTorus n 0) : f * g = g * f := by
  ext k
  rw [SmoothTorus.mul_coeff, SmoothTorus.mul_coeff]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun j ↦ k - j
      invFun := fun j ↦ k - j
      left_inv := fun j ↦ sub_sub_cancel k j
      right_inv := fun j ↦ sub_sub_cancel k j }
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [moyalPhase_zero_mat, one_mul, e, Equiv.coe_fn_mk, sub_sub_cancel]
  ring

/-- `SmoothTorus.tr` factorizes on products of left- and right-embedded smooth functions. -/
lemma smoothEmbedLeft_mul_right_tr {n₁ n₂ : ℕ} (f : SmoothTorus n₁ 0) (g : SmoothTorus n₂ 0) :
    SmoothTorus.tr (smoothEmbedLeft n₁ n₂ f * smoothEmbedRight n₁ n₂ g) =
      SmoothTorus.tr f * SmoothTorus.tr g := by
  rw [SmoothTorus.tr_apply, SmoothTorus.tr_apply, SmoothTorus.tr_apply, SmoothTorus.mul_coeff,
    tsum_eq_single (0 : Fin (n₁ + n₂) → ℤ)]
  · simp; rfl
  · intro j hj
    by_cases h1 : ∀ b : Fin n₂, j (Fin.natAdd n₁ b) = 0
    · have h2 : ¬ ∀ a : Fin n₁, (-j) (Fin.castAdd n₂ a) = 0 := fun hall ↦ hj <| funext fun i ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ h1 b) i
        exact neg_eq_zero.mp (hall a)
      simp only [smoothEmbedLeft_coeff, smoothEmbedRight_coeff, zero_sub, h1, h2, ↓reduceIte,
        mul_zero]
    · simp [h1]

/-- Step inclusion `TorusModel n 0 →⋆ₐ[ℂ] TorusModel (n + 1) 0` typed cleanly at parameter `0`. -/
noncomputable def torusZeroStepIncl (n : ℕ) : TorusModel n 0 →⋆ₐ[ℂ] TorusModel (n + 1) 0 :=
  torusStepIncl (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- Action of `torusZeroStepIncl n` on the $i$-th torus generator. -/
lemma torusZeroStepIncl_gen (n : ℕ) (i : Fin n) :
    torusZeroStepIncl n (torusGen n 0 i : TorusModel n 0) =
      (torusGen (n + 1) 0 i.castSucc : TorusModel (n + 1) 0) :=
  (torusGen_castSucc (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i).symm

/-- `torusZeroSuccEquiv n` sends `torusZeroStepIncl n a` to the constant loop at `a`. -/
lemma torusZeroSuccEquiv_zeroStepIncl (n : ℕ) (a : TorusModel n 0) :
    torusZeroSuccEquiv n (torusZeroStepIncl n a) = UnitalLoop.const (TorusModel n 0) a :=
  torusZeroSuccEquiv_stepIncl n a

/-- `torusZeroStepIncl n` intertwines `smoothToTorusModel` with `smoothEmbedLeft n 1`. -/
lemma torusZeroStepIncl_smoothToTorusModel (n : ℕ) (f : SmoothTorus n 0) :
    torusZeroStepIncl n (smoothToTorusModel Matrix.isAlternating_zero f) =
      smoothToTorusModel Matrix.isAlternating_zero (smoothEmbedLeft n 1 f) := by
  rw [smoothToTorusModel_apply, smoothToTorusModel_apply]
  have hsum : Summable fun k : Fin n → ℤ ↦ f.coeff k • weylBasis n 0 k :=
    Summable.of_norm ((f.summable_norm_coeff).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n 0 k)))
  have hcont : Continuous (torusZeroStepIncl n) := continuous_of_starAlgHom (torusZeroStepIncl n)
  have hmap := (hsum.hasSum.map (torusZeroStepIncl n).toAddMonoidHom hcont).tsum_eq.symm
  change (torusZeroStepIncl n).toAddMonoidHom (∑' k, f.coeff k • weylBasis n 0 k) = _
  rw [hmap]
  let ι : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun k ↦ Fin.append k 0
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ funext fun a ↦ by
    simpa [ι, Fin.append_left] using congrFun h (Fin.castAdd 1 a)
  have hsupp : Function.support (fun k : Fin (n + 1) → ℤ ↦
      (smoothEmbedLeft n 1 f).coeff k • weylBasis (n + 1) 0 k) ⊆ Set.range ι := fun k hk ↦ by
    by_contra hnot
    have hnz : ¬ ∀ b : Fin 1, k (Fin.natAdd n b) = 0 := fun hall ↦ hnot
      ⟨fun a ↦ k (Fin.castAdd 1 a), funext fun i ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [ι, Fin.append_left]
        · simp [ι, Fin.append_right, hall b]⟩
    exact hk (by simp [hnz])
  rw [← Function.Injective.tsum_eq hι_inj hsupp]
  refine tsum_congr fun k ↦ ?_
  have h0 : ∀ b : Fin 1, ι k (Fin.natAdd n b) = 0 := fun b ↦ by simp [ι, Fin.append_right]
  have hL : (fun a ↦ ι k (Fin.castAdd 1 a)) = k := funext fun a ↦ by simp [ι, Fin.append_left]
  change torusZeroStepIncl n (f.coeff k • weylBasis n 0 k) =
    (smoothEmbedLeft n 1 f).coeff (ι k) • weylBasis (n + 1) 0 (ι k)
  simp only [map_smul, smoothEmbedLeft_coeff, h0, hL]
  congr 1
  rw [weylBasis_zero_mat_eq_monomial, weylBasis_zero_mat_eq_monomial, torusMonomial_succ]
  have hlast : ι k (Fin.last n) = 0 := by
    have : Fin.last n = Fin.natAdd n 0 := Fin.ext (by simp)
    rw [this]; exact h0 0
  have hcast : (fun i : Fin n ↦ ι k i.castSucc) = k := hL
  rw [hlast, zpow_zero, OneMemClass.coe_one, mul_one]
  exact congrArg (torusZeroStepIncl n) (congrArg (torusMonomial n 0) hcast.symm)

/-- Step-inclusion formula for `torusChernHom` on commutative tori. -/
theorem torusChernHom_stepIncl (n : ℕ) (x : StarProjection.OrderedK0 (TorusModel n 0)) :
    torusChernHom Matrix.isAlternating_zero
        (StarProjection.OrderedK0.map (torusZeroStepIncl n) x) =
      extEmbedLeft (n₂ := 1) (torusChernHom Matrix.isAlternating_zero x) := by
  let f₁ : StarProjection.OrderedK0 (TorusModel n 0) →+ ExtForm (n + 1) :=
    (torusChernHom Matrix.isAlternating_zero).comp
      (StarProjection.OrderedK0.map (torusZeroStepIncl n))
  let f₂ : StarProjection.OrderedK0 (TorusModel n 0) →+ ExtForm (n + 1) :=
    { toFun := fun g ↦ extEmbedLeft (n₂ := 1) (torusChernHom Matrix.isAlternating_zero g)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        ext u; simp only [map_add, Pi.add_apply, extEmbedLeft_apply]; split_ifs <;> simp }
  change f₁ x = f₂ x
  refine DFunLike.congr_fun (StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z) x
  obtain ⟨Q, hQ, hst⟩ := exists_smoothLift_stablyEquiv Matrix.isAlternating_zero P
  have hk0 : StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P) =
      StarProjection.k0OfProj (Q.map (smoothToTorusModel Matrix.isAlternating_zero))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel Matrix.isAlternating_zero) hQ) := by
    rw [StarProjection.k0OfProj_def]
    exact congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr hst)
  rw [hk0]
  dsimp only [f₁, f₂, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [StarProjection.OrderedK0.map_k0OfProj,
    torusChernHom_smoothProj Matrix.isAlternating_zero Q hQ]
  have hQ' : IsStarProjection (Q.map (smoothEmbedLeft n 1)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (smoothEmbedLeft n 1) hQ
  have hcomm : (Q.map (smoothToTorusModel Matrix.isAlternating_zero)).map (torusZeroStepIncl n) =
      (Q.map (smoothEmbedLeft n 1)).map (smoothToTorusModel Matrix.isAlternating_zero) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply]; exact torusZeroStepIncl_smoothToTorusModel n (Q i j)
  rw [k0OfProj_eq_of_eq _
      (StarProjection.MatrixProjection.isStarProjection_map_matrix
        (smoothToTorusModel Matrix.isAlternating_zero) hQ') hcomm,
    torusChernHom_smoothProj Matrix.isAlternating_zero _ hQ']
  let S₂ : SmoothTraceAlg 1 ℂ :=
    { deriv := fun _ ↦ 0
      deriv_mul := fun _ _ _ ↦ by simp
      deriv_comm := fun _ _ _ ↦ rfl
      tr := LinearMap.id
      tr_mul_comm := fun x y ↦ mul_comm x y
      tr_deriv := fun _ _ ↦ rfl }
  let ι₁ := matrixMapAlgHom (m := P.size) (smoothEmbedLeft n 1).toAlgHom
  let ι₂ : ℂ →ₐ[ℂ] Matrix (Fin P.size) (Fin P.size) (SmoothTorus (n + 1) 0) :=
    Algebra.ofId ℂ _
  have hch1 : S₂.chernChar (1 : ℂ) = Pi.single ∅ 1 := by
    ext s
    by_cases hs : s = ∅
    · subst hs; simp [S₂, SmoothTraceAlg.chernChar_empty]
    · rw [Pi.single_eq_of_ne hs, SmoothTraceAlg.chernChar_def, Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      cases r with
      | zero => exact S₂.chernDeg_eq_zero_of_ne_card 0 1 (by simp [Finset.card_eq_zero.not.mpr hs])
      | succ r =>
        have hd0 : S₂.formDiff (formOf0 (1 : ℂ)) = 0 := by
          funext u; simp [S₂, SmoothTraceAlg.formDiff_apply]
        have hpow0 : formPow (S₂.formDiff (formOf0 (1 : ℂ))) (2 * (r + 1)) = 0 := by
          rw [hd0, Nat.mul_succ, formPow_succ, formMul_zero_right]
        rw [SmoothTraceAlg.chernDeg_def, hpow0, formMul_zero_right]
        simp
  have hext := SmoothTraceAlg.chernChar_externalProd
    ((SmoothTorus.smoothTraceAlg n 0).matrix P.size) S₂
    ((SmoothTorus.smoothTraceAlg (n + 1) 0).matrix P.size) ι₁ ι₂
    (fun X c ↦ by simp [ι₂, Algebra.commutes])
    (fun a X ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [ι₁, matrixMapAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.map_apply, SmoothTraceAlg.matrix_deriv_apply,
        SmoothTorus.smoothTraceAlg_deriv]
      exact smoothEmbedLeft_deriv_castAdd a (X i j))
    (fun b X ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [ι₁, matrixMapAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.map_apply, SmoothTraceAlg.matrix_deriv_apply,
        SmoothTorus.smoothTraceAlg_deriv, Matrix.zero_apply]
      exact smoothEmbedLeft_deriv_natAdd b (X i j))
    (fun a c ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
        Matrix.zero_apply, ι₂, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
      split_ifs
      · ext k
        by_cases hk : k = 0
        · subst hk; simp [SmoothTorus.one_coeff]
        · simp [SmoothTorus.one_coeff, hk]
      · simp)
    (fun b c ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
        S₂, LinearMap.zero_apply, map_zero, Matrix.zero_apply, ι₂, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
      split_ifs
      · ext k
        by_cases hk : k = 0
        · subst hk; simp [SmoothTorus.one_coeff]
        · simp [SmoothTorus.one_coeff, hk]
      · simp)
    (fun X c ↦ by
      simp only [SmoothTraceAlg.matrix_tr_apply, SmoothTorus.smoothTraceAlg_tr, S₂,
        LinearMap.id_apply, ι₂, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, Matrix.smul_apply, SmoothTorus.smul_coeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c * (smoothEmbedLeft n 1 (X i i)).coeff 0 = (X i i).coeff 0 * c
      rw [smoothEmbedLeft_coeff]
      simp only [Pi.zero_apply, forall_const, ↓reduceIte]
      exact mul_comm c ((X i i).coeff 0))
    hQ.1.eq (mul_one 1)
  have hQmul : ι₁ Q * ι₂ 1 = Q.map (smoothEmbedLeft n 1) := by
    rw [map_one, mul_one]; rfl
  rw [← hQmul, hext, hch1, extEmbedRight_single]
  ext u
  rw [extWedge_apply, Finset.sum_eq_single u]
  · simp
  · intro s hs hne
    have hsdiff : u \ s ≠ ∅ := by
      intro h0
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hs)
        (Finset.sdiff_eq_empty_iff_subset.mp h0))
    simp [Pi.single_eq_of_ne hsdiff]
  · intro hnot; exact absurd (Finset.mem_powerset_self u) hnot

end CommutativeTorusChern

end CStarAlgebra
