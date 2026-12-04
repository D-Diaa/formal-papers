module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order

/-!
# Finite-Group Unitary Symmetry Reduction for Semidefinite Programs

Reusable foundations for symmetry reduction of finite-dimensional complex semidefinite programs
under a finite group $G$ acting by unitary conjugation $\Phi : G \to U(n)$, together with the
Hilbert–Schmidt structure-constant algebra of an orthonormal basis of the intertwiner
$*$-subalgebra $\mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n)$. All results are proved under standard
Lean axioms.

## Main definitions

- `PaperLib.Optimization.CStarSDP.IsUnitaryInvariant`: unitary conjugation invariance
  $\Phi(g) F \Phi(g)^* = F$ for all $g \in G$.
- `PaperLib.Optimization.CStarSDP.unitaryCommutant`: the intertwiner $*$-subalgebra
  $\mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n) = \{X \in \mathbb{C}^{n \times n} \mid
  \forall g \in G,\, \Phi(g) X = X \Phi(g)\}$.
- `PaperLib.Optimization.CStarSDP.reynoldsAvg`: the Reynolds group-averaging projection
  $\mathcal{R}_G(\rho) = \frac{1}{|G|} \sum_{g \in G} \Phi(g) \rho \Phi(g)^*$.
- `PaperLib.Optimization.CStarSDP.hsInner`: the Hilbert–Schmidt sesquilinear inner product
  $\langle X, Y \rangle_{\mathrm{HS}} = \mathrm{tr}(X^* Y)$ on $\mathbb{C}^{n \times n}$.
- `PaperLib.Optimization.CStarSDP.structureConst`: structure constants
  $\lambda_{i j k} = \mathrm{tr}(B_k^* (B_i B_j))$ for a family $(B_i)_{i \in m}$.
- `PaperLib.Optimization.CStarSDP.regularRepMatrix`: regular-representation matrices
  $(L_k)_{i,j} = \lambda_{i j k}$.

## Main results

- `PaperLib.Optimization.CStarSDP.isUnitaryInvariant_iff_comm`,
  `PaperLib.Optimization.CStarSDP.mem_unitaryCommutant_iff`,
  `PaperLib.Optimization.CStarSDP.mem_unitaryCommutant_iff_comm`: equivalences between unitary
  invariance, commutation with $\Phi(g)$, and membership in the commutant subalgebra.
- `PaperLib.Optimization.CStarSDP.reynoldsAvg_mem_unitaryCommutant`,
  `PaperLib.Optimization.CStarSDP.reynoldsAvg_eq_self_of_mem_unitaryCommutant`,
  `PaperLib.Optimization.CStarSDP.reynoldsAvg_idempotent`: $\mathcal{R}_G$ is an idempotent
  projection onto $\mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n)$.
- `PaperLib.Optimization.CStarSDP.posSemidef_reynoldsAvg`,
  `PaperLib.Optimization.CStarSDP.posDef_reynoldsAvg`: $\mathcal{R}_G$ preserves positive
  semidefiniteness and positive definiteness (hence preserves Slater strict feasibility).
- `PaperLib.Optimization.CStarSDP.trace_reynoldsAvg_mul_of_isUnitaryInvariant`: cyclicity of trace
  yields $\mathrm{tr}(\mathcal{R}_G(\rho) F) = \mathrm{tr}(\rho F)$ for $G$-invariant $F$.
- `PaperLib.Optimization.CStarSDP.symmetricSDP_sInf_eq_commutant`,
  `PaperLib.Optimization.CStarSDP.symmetricSDP_sSup_eq_commutant`,
  `PaperLib.Optimization.CStarSDP.exists_invariant_maxOptimal_of_optimal`,
  `PaperLib.Optimization.CStarSDP.exists_invariant_slater_of_slater`: exact SDP symmetry
  reduction, invariant optimizer projection, and invariant Slater-point existence.
- `PaperLib.Optimization.CStarSDP.hsInner_sum_right`,
  `PaperLib.Optimization.CStarSDP.hsInner_smul_right`,
  `PaperLib.Optimization.CStarSDP.mul_eq_sum_structureConst`: Hilbert–Schmidt linearity and
  structure-constant basis expansion $B_i B_j = \sum_k \lambda_{i j k} B_k$.

## References

- K. Gatermann and P. A. Parrilo, *Symmetry groups, semidefinite programs, and sums of squares*,
  Journal of Pure and Applied Algebra, 2004, `doi:10.1016/j.jpaa.2003.12.011`.
- C. Bachoc, D. C. Gijswijt, A. Schrijver, and F. Vallentin, *Invariant Semidefinite Programs*,
  in *Handbook on Semidefinite, Conic and Polynomial Optimization*, Springer, 2012,
  `doi:10.1007/978-1-4614-0769-0_9`.
- G. Blekherman, P. A. Parrilo, and R. R. Thomas, *Semidefinite Optimization and Convex Algebraic
  Geometry*, Society for Industrial and Applied Mathematics, 2012,
  `doi:10.1137/1.9781611972290`.
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, Society for Industrial and Applied Mathematics, 1994,
  `doi:10.1137/1.9781611970777`.
-/

public section

open scoped ComplexOrder MatrixOrder BigOperators Matrix

namespace PaperLib.Optimization.CStarSDP

section UnitarySymmetry

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n]

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop

private lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop

/-- A matrix $F \in \mathbb{C}^{n \times n}$ is invariant under a unitary group representation
$\Phi : G \to U(n)$ if $\Phi(g) F \Phi(g)^* = F$ for all $g \in G$. -/
def IsUnitaryInvariant (Φ : G →* Matrix.unitaryGroup n ℂ) (F : Matrix n n ℂ) : Prop :=
  ∀ g : G, (Φ g : Matrix n n ℂ) * F * (Φ g : Matrix n n ℂ)ᴴ = F

/-- Definitional characterization of `PaperLib.Optimization.CStarSDP.IsUnitaryInvariant`. -/
lemma isUnitaryInvariant_def (Φ : G →* Matrix.unitaryGroup n ℂ) (F : Matrix n n ℂ) :
    IsUnitaryInvariant Φ F ↔
      ∀ g : G, (Φ g : Matrix n n ℂ) * F * (Φ g : Matrix n n ℂ)ᴴ = F := by rfl

/-- Unitary invariance $\Phi(g) F \Phi(g)^* = F$ is equivalent to commutation
$\Phi(g) F = F \Phi(g)$ for all $g \in G$. -/
theorem isUnitaryInvariant_iff_comm (Φ : G →* Matrix.unitaryGroup n ℂ) (F : Matrix n n ℂ) :
    IsUnitaryInvariant Φ F ↔ ∀ g : G, (Φ g : Matrix n n ℂ) * F = F * (Φ g : Matrix n n ℂ) := by
  constructor
  · intro h g
    have hmul := congrArg (fun X ↦ X * (Φ g : Matrix n n ℂ)) (h g)
    simpa only [Matrix.mul_assoc, unitary_conjTranspose_mul (Φ g), Matrix.mul_one] using hmul
  · intro h g
    rw [h g, Matrix.mul_assoc, unitary_mul_conjTranspose (Φ g), Matrix.mul_one]

/-- The intertwiner *-subalgebra (commutant)
$\mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n) = \{X \in \mathbb{C}^{n \times n} \mid
\forall g \in G,\, \Phi(g) X = X \Phi(g)\}$ of a unitary representation $\Phi$. -/
def unitaryCommutant (Φ : G →* Matrix.unitaryGroup n ℂ) : StarSubalgebra ℂ (Matrix n n ℂ) where
  carrier := {X : Matrix n n ℂ | IsUnitaryInvariant Φ X}
  mul_mem' {X Y} hX hY := by
    change IsUnitaryInvariant Φ X at hX
    change IsUnitaryInvariant Φ Y at hY
    change IsUnitaryInvariant Φ (X * Y)
    rw [isUnitaryInvariant_iff_comm] at hX hY ⊢
    intro g
    rw [← Matrix.mul_assoc, hX g, Matrix.mul_assoc, hY g, Matrix.mul_assoc]
  one_mem' g := by
    rw [Matrix.mul_one, unitary_mul_conjTranspose (Φ g)]
  add_mem' {X Y} hX hY g := by
    rw [Matrix.mul_add, Matrix.add_mul, hX g, hY g]
  zero_mem' g := by
    simp
  algebraMap_mem' c g := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      unitary_mul_conjTranspose (Φ g)]
  star_mem' {X} hX g := by
    have h := congrArg Matrix.conjTranspose (hX g)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h

/-- Membership in `PaperLib.Optimization.CStarSDP.unitaryCommutant Φ` is unitary invariance. -/
@[simp, grind =]
lemma mem_unitaryCommutant_iff (Φ : G →* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    X ∈ unitaryCommutant Φ ↔ IsUnitaryInvariant Φ X := by rfl

/-- Membership in `PaperLib.Optimization.CStarSDP.unitaryCommutant Φ` is equivalent to commuting
with all $\Phi(g)$. -/
theorem mem_unitaryCommutant_iff_comm (Φ : G →* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    X ∈ unitaryCommutant Φ ↔ ∀ g : G, (Φ g : Matrix n n ℂ) * X = X * (Φ g : Matrix n n ℂ) :=
  isUnitaryInvariant_iff_comm Φ X

end UnitarySymmetry

section Reynolds

variable {G n : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]

/-- The Reynolds group-averaging linear operator
$\mathcal{R}_G(\rho) = \frac{1}{|G|} \sum_{g \in G} \Phi(g) \rho \Phi(g)^*$ for a finite
group $G$ with unitary representation $\Phi : G \to U(n)$. -/
noncomputable def reynoldsAvg (Φ : G →* Matrix.unitaryGroup n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ
  map_add' ρ₁ ρ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_comm c, RingHom.id_apply]

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.reynoldsAvg`. -/
lemma reynoldsAvg_def (Φ : G →* Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    reynoldsAvg Φ ρ =
      ((Fintype.card G : ℂ)⁻¹) •
        ∑ g : G, (Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ := by
  rfl

/-- Evaluation of `PaperLib.Optimization.CStarSDP.reynoldsAvg`. -/
@[grind =]
lemma reynoldsAvg_apply (Φ : G →* Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    reynoldsAvg Φ ρ =
      ((Fintype.card G : ℂ)⁻¹) •
        ∑ g : G, (Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ := by
  rfl

/-- The Reynolds average $\mathcal{R}_G(\rho)$ is always $G$-invariant (lies in the
intertwiner algebra `unitaryCommutant Φ`). -/
theorem reynoldsAvg_mem_unitaryCommutant (Φ : G →* Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    reynoldsAvg Φ ρ ∈ unitaryCommutant Φ := by
  intro h
  rw [reynoldsAvg_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have hterm : ∀ g : G,
      (Φ h : Matrix n n ℂ) * ((Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ) *
        (Φ h : Matrix n n ℂ)ᴴ =
      (Φ (h * g) : Matrix n n ℂ) * ρ * (Φ (h * g) : Matrix n n ℂ)ᴴ := by
    intro g
    rw [map_mul, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl

/-- On any $G$-invariant matrix, the Reynolds average is the identity. -/
theorem reynoldsAvg_eq_self_of_mem_unitaryCommutant (Φ : G →* Matrix.unitaryGroup n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ ∈ unitaryCommutant Φ) :
    reynoldsAvg Φ ρ = ρ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [reynoldsAvg_apply]
  have hconst : ∀ g : G, (Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ = ρ :=
    (mem_unitaryCommutant_iff Φ ρ).mp hρ
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- The Reynolds average is idempotent:
$\mathcal{R}_G(\mathcal{R}_G(\rho)) = \mathcal{R}_G(\rho)$. -/
theorem reynoldsAvg_idempotent (Φ : G →* Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    reynoldsAvg Φ (reynoldsAvg Φ ρ) = reynoldsAvg Φ ρ :=
  reynoldsAvg_eq_self_of_mem_unitaryCommutant Φ (reynoldsAvg_mem_unitaryCommutant Φ ρ)

omit [Group G] in
private lemma complex_inv_card_nonneg :
    (0 : ℂ) ≤ ((Fintype.card G : ℂ)⁻¹) := by
  rw [show ((Fintype.card G : ℂ)⁻¹) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by simp]
  rw [Complex.nonneg_iff]
  exact ⟨by simp, by simp⟩

private lemma posSemidef_unitary_conj (U : Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

private lemma posDef_unitary_conj (U : Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) : ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · exact (posSemidef_unitary_conj U hρ.posSemidef).isHermitian
  · intro x hx
    have hy : (U : Matrix n n ℂ)ᴴ *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      have h1 := congrArg ((U : Matrix n n ℂ) *ᵥ ·) hzero
      rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose U, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hdot : star x ⬝ᵥ (((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ) *ᵥ x) =
        star ((U : Matrix n n ℂ)ᴴ *ᵥ x) ⬝ᵥ (ρ *ᵥ ((U : Matrix n n ℂ)ᴴ *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      congr 1
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
        mul_comm]
    rw [hdot]
    exact hρ.dotProduct_mulVec_pos hy

/-- The Reynolds average preserves positive semidefiniteness. -/
theorem posSemidef_reynoldsAvg (Φ : G →* Matrix.unitaryGroup n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (reynoldsAvg Φ ρ).PosSemidef := by
  rw [reynoldsAvg_apply]
  refine Matrix.PosSemidef.smul ?_ (complex_inv_card_nonneg (G := G))
  have hsum : ∀ s : Finset G,
      (∑ g ∈ s, (Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ).PosSemidef := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_unitary_conj (Φ a) hρ).add ih
  exact hsum Finset.univ

/-- The Reynolds average preserves positive definiteness (and hence Slater strict feasibility). -/
theorem posDef_reynoldsAvg (Φ : G →* Matrix.unitaryGroup n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (reynoldsAvg Φ ρ).PosDef := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : (0 : ℂ) < ((Fintype.card G : ℂ)⁻¹) := by
    rw [show ((Fintype.card G : ℂ)⁻¹) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    rw [Complex.pos_iff]
    exact ⟨by simpa using inv_pos.mpr hcard_pos, by simp⟩
  rw [reynoldsAvg_apply]
  refine Matrix.PosDef.smul ?_ hinv_pos
  have hsum_pos : ∀ (s : Finset G), s.Nonempty →
      (∑ g ∈ s, (Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ).PosDef := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using posDef_unitary_conj (Φ a) hρ
      · exact (posDef_unitary_conj (Φ a) hρ).add (ih hne)
  exact hsum_pos Finset.univ Finset.univ_nonempty

/-- Cyclicity of trace invariance: for any $G$-invariant matrix $F$,
$\mathrm{tr}(\mathcal{R}_G(\rho) F) = \mathrm{tr}(\rho F)$. -/
theorem trace_reynoldsAvg_mul_of_isUnitaryInvariant (Φ : G →* Matrix.unitaryGroup n ℂ)
    (ρ : Matrix n n ℂ) {F : Matrix n n ℂ} (hF : IsUnitaryInvariant Φ F) :
    (reynoldsAvg Φ ρ * F).trace = (ρ * F).trace := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [reynoldsAvg_apply, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum]
  have hterm : ∀ g : G,
      ((Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ * F).trace = (ρ * F).trace := by
    intro g
    have hcomm := (isUnitaryInvariant_iff_comm Φ F).mp hF g
    calc
      ((Φ g : Matrix n n ℂ) * ρ * (Φ g : Matrix n n ℂ)ᴴ * F).trace
          = ((Φ g : Matrix n n ℂ) * (ρ * (Φ g : Matrix n n ℂ)ᴴ * F)).trace := by
              simp only [Matrix.mul_assoc]
      _ = ((ρ * (Φ g : Matrix n n ℂ)ᴴ * F) * (Φ g : Matrix n n ℂ)).trace :=
              Matrix.trace_mul_comm _ _
      _ = (ρ * ((Φ g : Matrix n n ℂ)ᴴ * (F * (Φ g : Matrix n n ℂ)))).trace := by
              simp only [Matrix.mul_assoc]
      _ = (ρ * ((Φ g : Matrix n n ℂ)ᴴ * ((Φ g : Matrix n n ℂ) * F))).trace := by
              rw [← hcomm]
      _ = (ρ * (((Φ g : Matrix n n ℂ)ᴴ * (Φ g : Matrix n n ℂ)) * F)).trace := by
              simp only [Matrix.mul_assoc]
      _ = (ρ * F).trace := by rw [unitary_conjTranspose_mul (Φ g), Matrix.one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

end Reynolds

section SymmetryReduction

variable {G n : Type*} [Group G] [Finite G] [Fintype n] [DecidableEq n]

/-- **Symmetry Reduction of SDPs (minimization form)**: If the objective $F_0$ and every
constraint matrix $F_j$ are invariant under a finite unitary group representation $\Phi$, then
restricting the SDP to $G$-invariant PSD matrices $\rho \in \mathrm{End}_{\mathbb{C}G}
(\mathbb{C}^n)$ preserves the exact optimal value. -/
theorem symmetricSDP_sInf_eq_commutant {ι : Type*} (Φ : G →* Matrix.unitaryGroup n ℂ)
    (F₀ : Matrix n n ℂ) (F : ι → Matrix n n ℂ) (f : ι → ℝ)
    (hF₀ : IsUnitaryInvariant Φ F₀) (hF : ∀ i, IsUnitaryInvariant Φ (F i)) :
    sInf ((fun ρ : Matrix n n ℂ ↦ (((ρ * F₀).trace).re : EReal)) ''
      {ρ : Matrix n n ℂ | ρ.PosSemidef ∧ ∀ i, ((ρ * F i).trace).re ≤ f i}) =
    sInf ((fun ρ : Matrix n n ℂ ↦ (((ρ * F₀).trace).re : EReal)) ''
      {ρ : Matrix n n ℂ | ρ.PosSemidef ∧ ρ ∈ unitaryCommutant Φ ∧
        ∀ i, ((ρ * F i).trace).re ≤ f i}) := by
  have : Fintype G := Fintype.ofFinite G
  congr 1
  ext r
  constructor
  · rintro ⟨ρ, ⟨hρ, hle⟩, rfl⟩
    refine ⟨reynoldsAvg Φ ρ, ⟨posSemidef_reynoldsAvg Φ hρ,
      reynoldsAvg_mem_unitaryCommutant Φ ρ, fun i ↦ ?_⟩, ?_⟩
    · rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ (hF i)]
      exact hle i
    · dsimp only
      rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ hF₀]
  · rintro ⟨ρ, ⟨hρ, _, hle⟩, rfl⟩
    exact ⟨ρ, ⟨hρ, hle⟩, rfl⟩

/-- **Symmetry Reduction of SDPs (maximization form)**: Dual to `symmetricSDP_sInf_eq_commutant`,
restricting the maximization SDP to $\rho \in \mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n)$
preserves the exact supremum. -/
theorem symmetricSDP_sSup_eq_commutant {ι : Type*} (Φ : G →* Matrix.unitaryGroup n ℂ)
    (F₀ : Matrix n n ℂ) (F : ι → Matrix n n ℂ) (f : ι → ℝ)
    (hF₀ : IsUnitaryInvariant Φ F₀) (hF : ∀ i, IsUnitaryInvariant Φ (F i)) :
    sSup ((fun ρ : Matrix n n ℂ ↦ (((ρ * F₀).trace).re : EReal)) ''
      {ρ : Matrix n n ℂ | ρ.PosSemidef ∧ ∀ i, ((ρ * F i).trace).re ≤ f i}) =
    sSup ((fun ρ : Matrix n n ℂ ↦ (((ρ * F₀).trace).re : EReal)) ''
      {ρ : Matrix n n ℂ | ρ.PosSemidef ∧ ρ ∈ unitaryCommutant Φ ∧
        ∀ i, ((ρ * F i).trace).re ≤ f i}) := by
  have : Fintype G := Fintype.ofFinite G
  congr 1
  ext r
  constructor
  · rintro ⟨ρ, ⟨hρ, hle⟩, rfl⟩
    refine ⟨reynoldsAvg Φ ρ, ⟨posSemidef_reynoldsAvg Φ hρ,
      reynoldsAvg_mem_unitaryCommutant Φ ρ, fun i ↦ ?_⟩, ?_⟩
    · rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ (hF i)]
      exact hle i
    · dsimp only
      rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ hF₀]
  · rintro ⟨ρ, ⟨hρ, _, hle⟩, rfl⟩
    exact ⟨ρ, ⟨hρ, hle⟩, rfl⟩

/-- Any optimal solution of a $G$-symmetric maximization SDP projects via `reynoldsAvg Φ` to an
optimal solution in $\mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n)$. -/
theorem exists_invariant_maxOptimal_of_optimal {ι : Type*} (Φ : G →* Matrix.unitaryGroup n ℂ)
    (F₀ : Matrix n n ℂ) (F : ι → Matrix n n ℂ) (f : ι → ℝ)
    (hF₀ : IsUnitaryInvariant Φ F₀) (hF : ∀ i, IsUnitaryInvariant Φ (F i))
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (hle₀ : ∀ i, ((ρ₀ * F i).trace).re ≤ f i)
    (hopt : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → (∀ i, ((ρ * F i).trace).re ≤ f i) →
      ((ρ * F₀).trace).re ≤ ((ρ₀ * F₀).trace).re) :
    ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ ∈ unitaryCommutant Φ ∧
      (∀ i, ((ρ * F i).trace).re ≤ f i) ∧
      ∀ σ : Matrix n n ℂ, σ.PosSemidef → (∀ i, ((σ * F i).trace).re ≤ f i) →
        ((σ * F₀).trace).re ≤ ((ρ * F₀).trace).re := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨reynoldsAvg Φ ρ₀, posSemidef_reynoldsAvg Φ hρ₀,
    reynoldsAvg_mem_unitaryCommutant Φ ρ₀, fun i ↦ ?_, fun σ hσ hleσ ↦ ?_⟩
  · rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ₀ (hF i)]
    exact hle₀ i
  · rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ₀ hF₀]
    exact hopt σ hσ hleσ

/-- If a $G$-symmetric SDP admits a strictly feasible (Slater) point $\rho \succ 0$ with
$\mathrm{Re} \mathrm{tr}(\rho F_i) < f_i$, then $\mathcal{R}_G(\rho)$ is a $G$-invariant
Slater point in $\mathrm{End}_{\mathbb{C}G}(\mathbb{C}^n)$. -/
theorem exists_invariant_slater_of_slater {ι : Type*} (Φ : G →* Matrix.unitaryGroup n ℂ)
    (F : ι → Matrix n n ℂ) (f : ι → ℝ)
    (hF : ∀ i, IsUnitaryInvariant Φ (F i))
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosDef) (hlt₀ : ∀ i, ((ρ₀ * F i).trace).re < f i) :
    ∃ ρ : Matrix n n ℂ, ρ.PosDef ∧ ρ ∈ unitaryCommutant Φ ∧
      ∀ i, ((ρ * F i).trace).re < f i := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨reynoldsAvg Φ ρ₀, posDef_reynoldsAvg Φ hρ₀,
    reynoldsAvg_mem_unitaryCommutant Φ ρ₀, fun i ↦ ?_⟩
  rw [trace_reynoldsAvg_mul_of_isUnitaryInvariant Φ ρ₀ (hF i)]
  exact hlt₀ i

end SymmetryReduction

section StructureConstants

variable {n m : Type*} [Fintype n]

/-- The Hilbert–Schmidt sesquilinear inner product $\langle X, Y \rangle_{\mathrm{HS}} =
\mathrm{tr}(X^* Y)$ on $\mathbb{C}^{n \times n}$. -/
def hsInner (X Y : Matrix n n ℂ) : ℂ :=
  (Xᴴ * Y).trace

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.hsInner`. -/
lemma hsInner_def (X Y : Matrix n n ℂ) : hsInner X Y = (Xᴴ * Y).trace := by rfl

/-- Linearity of `hsInner` in the second argument (sum). -/
theorem hsInner_sum_right {α : Type*} (s : Finset α) (X : Matrix n n ℂ) (Y : α → Matrix n n ℂ) :
    hsInner X (∑ a ∈ s, Y a) = ∑ a ∈ s, hsInner X (Y a) := by
  simp only [hsInner_def, Matrix.mul_sum, Matrix.trace_sum]

/-- Linearity of `hsInner` in the second argument (scalar multiplication). -/
theorem hsInner_smul_right (X Y : Matrix n n ℂ) (c : ℂ) :
    hsInner X (c • Y) = c * hsInner X Y := by
  simp only [hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The structure constants $\lambda_{i j k} = \mathrm{tr}(B_k^* (B_i B_j))$ of a family
$(B_i)_{i \in m}$ in $\mathbb{C}^{n \times n}$. -/
def structureConst (B : m → Matrix n n ℂ) (i j k : m) : ℂ :=
  hsInner (B k) (B i * B j)

/-- Definitional formula for `PaperLib.Optimization.CStarSDP.structureConst`. -/
lemma structureConst_def (B : m → Matrix n n ℂ) (i j k : m) :
    structureConst B i j k = hsInner (B k) (B i * B j) := by rfl

/-- The regular-representation matrix $(L_k)_{i,j} := \lambda_{i j k}$ associated to a basis
$(B_i)_{i \in m}$. -/
def regularRepMatrix (B : m → Matrix n n ℂ) (k : m) : Matrix m m ℂ :=
  Matrix.of fun i j ↦ structureConst B i j k

/-- Evaluation of `PaperLib.Optimization.CStarSDP.regularRepMatrix`. -/
@[simp, grind =]
lemma regularRepMatrix_apply (B : m → Matrix n n ℂ) (k i j : m) :
    regularRepMatrix B k i j = structureConst B i j k := by rfl

/-- For a Hilbert–Schmidt orthonormal basis $(B_i)_{i \in m}$ spanning a subalgebra $S \subseteq
\mathbb{C}^{n \times n}$, every product $B_i B_j$ expands as
$B_i B_j = \sum_k \lambda_{i j k} B_k$. -/
theorem mul_eq_sum_structureConst [Fintype m] [DecidableEq m] (B : m → Matrix n n ℂ)
    (hOrtho : ∀ a b : m, hsInner (B a) (B b) = if a = b then 1 else 0)
    (hClosed : ∀ i j : m, B i * B j ∈ Submodule.span ℂ (Set.range B))
    (i j : m) :
    B i * B j = ∑ k : m, structureConst B i j k • B k := by
  have hmem := hClosed i j
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hc_eq : ∀ k : m, c k = structureConst B i j k := by
    intro k
    rw [structureConst_def, ← hc, hsInner_sum_right]
    simp_rw [hsInner_smul_right, hOrtho k]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [Ne.symm hlk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [← hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hc_eq k]

end StructureConstants

end PaperLib.Optimization.CStarSDP
