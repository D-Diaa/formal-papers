module

public import PaperLib.NumberTheory.AutomorphicForm.IwasawaTruncation
public import PaperLib.NumberTheory.AutomorphicForm.ToricEmbedding
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.AdelicTwistedAutomorphisms
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.TwistedAutomorphicKernel
public import Mathlib.Algebra.QuadraticAlgebra.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Two Twisted Norm Reducibility, Iwasawa Height Product Laws, and Siegel-Cusp Borel Vanishing

This module establishes rank-two ($\mathrm{GL}_2$) twisted norm reducibility into the standard Borel
subgroup, the sharp equal-eigenvalue counterexample over $\mathbb{Q}[i]$, and Bruhat–Iwasawa
Siegel-cusp Borel reduction and elliptic compact-support vanishing under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace AutomorphicForm

/-- Standard Borel membership in $\mathrm{GL}_2(R)$: $g \in B(R) \iff g_{1, 0} = 0$. -/
theorem mem_borelBlockPartitionTwo_iff {R : Type*} [CommRing R] (g : GL (Fin 2) R) :
    g ∈ blockParabolicSubgroup borelBlockPartitionTwo R ↔ g.val 1 0 = 0 := by
  rw [mem_blockParabolicSubgroup_iff]
  refine ⟨fun hg ↦ hg.1 1 0 (by rw [borelBlockPartitionTwo_blockOf]; decide), fun h10 ↦ ?_⟩
  have hmul := congrArg (fun M : GL (Fin 2) R ↦ M.val 1 0) (mul_inv_cancel g)
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two] at hmul
  change g.val 1 0 * (g⁻¹).val 0 0 + g.val 1 1 * (g⁻¹).val 1 0 = 0 at hmul
  rw [h10, zero_mul, zero_add] at hmul
  have hdet_u : IsUnit (g.val 0 0 * g.val 1 1) := by
    have hu : IsUnit g.val.det := (Matrix.GeneralLinearGroup.det g).isUnit
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hu
  have hinv10 : (g⁻¹).val 1 0 = 0 :=
    (isUnit_of_mul_isUnit_right hdet_u).mul_left_cancel (by rw [hmul, mul_zero])
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> rw [borelBlockPartitionTwo_blockOf] at hij <;>
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  exacts [h10, hinv10]

/-! ### 1. Rank-Two Twisted Norm Reducibility and Equal-Eigenvalue Counterexample -/

section GL2TwistedNormReducibility

private lemma mulVec_fin_two {R : Type*} [CommSemiring R] (M : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) :
    M.mulVec v = ![M 0 0 * v 0 + M 0 1 * v 1, M 1 0 * v 0 + M 1 1 * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma exists_twisted_eigenvector_fin_two {E : Type*} [Field E]
    (A : Matrix (Fin 2) (Fin 2) E) {α β : E} (hαβ : α ≠ β)
    (htr : Matrix.trace A = α + β) (hdet : Matrix.det A = α * β) :
    ∃ v : Fin 2 → E, v ≠ 0 ∧ Matrix.mulVec A v = α • v := by
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet
  have hchar : (A 0 0 - α) * (A 1 1 - α) - A 0 1 * A 1 0 = 0 := by linear_combination hdet - α * htr
  by_cases h01 : A 0 1 = 0 ∧ A 0 0 - α = 0
  · have h00_eq : A 0 0 = α := sub_eq_zero.mp h01.2
    have hne : A 1 1 - α ≠ 0 :=
      (add_left_cancel (h00_eq ▸ htr) : A 1 1 = β) ▸ sub_ne_zero.mpr hαβ.symm
    refine ⟨![A 1 1 - α, -A 1 0], fun hz ↦ hne (congrFun hz 0), ?_⟩
    ext i; fin_cases i
    · simp [mulVec_fin_two, h01.1, h00_eq]
    · simp [mulVec_fin_two]; ring
  · refine ⟨![-A 0 1, A 0 0 - α], fun hz ↦ h01 ⟨neg_eq_zero.mp (congrFun hz 0), congrFun hz 1⟩, ?_⟩
    ext i; fin_cases i <;> simp [mulVec_fin_two]
    · ring
    · linear_combination hchar

private lemma exists_gl2_twisted_lower_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) (v w : Fin 2 → E)
    (hw : w = δ.val.mulVec fun j ↦ σ (v j))
    (Gmat Ginv : Matrix (Fin 2) (Fin 2) E) (hGG : Gmat * Ginv = 1) (hG'G : Ginv * Gmat = 1)
    (h0 : Gmat 0 0 = v 0) (h1 : Gmat 1 0 = v 1) (hkill : Ginv 1 0 * w 0 + Ginv 1 1 * w 1 = 0) :
    ∃ g : GL (Fin 2) E, (g⁻¹ * δ * glGaloisAut 2 σ g).val 1 0 = 0 := by
  let g : GL (Fin 2) E := ⟨Gmat, Ginv, hGG, hG'G⟩
  have hprod : (g⁻¹ * δ * glGaloisAut 2 σ g).val = Ginv * (δ.val * (glGaloisAut 2 σ g).val) := by
    rw [mul_assoc, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]; rfl
  have hcol : ∀ i : Fin 2, (δ.val * (glGaloisAut 2 σ g).val) i 0 = w i := fun i ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two, glGaloisAut_apply, glGaloisAut_apply, hw,
      mulVec_fin_two]
    change δ.val i 0 * σ (Gmat 0 0) + δ.val i 1 * σ (Gmat 1 0) = _
    rw [h0, h1]; fin_cases i <;> simp
  exact ⟨g, by rw [hprod, Matrix.mul_apply, Fin.sum_univ_two, hcol 0, hcol 1, hkill]⟩

/-- **Twisted norm reducibility into the Borel subgroup for $\mathrm{GL}_2(E)$**: for a field
extension $E/F$, involution $\sigma \in \mathrm{Aut}_F(E)$, and $\delta \in \mathrm{GL}_2(E)$,
if $N = \delta \cdot \sigma(\delta)$ has distinct eigenvalues $\alpha \neq \beta$ with
$\alpha \in F$, then $\delta$ is $\sigma$-twisted conjugate into $B(E)$. -/
theorem exists_twistedConj_borel_of_norm_distinct_eigenvalues
    {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (δ : GL (Fin 2) E) {α β : E} (hαβ : α ≠ β) (hαF : α ∈ Set.range (algebraMap F E))
    (htr : Matrix.trace (δ * glGaloisAut 2 σ δ).val = α + β)
    (hdet : Matrix.det (δ * glGaloisAut 2 σ δ).val = α * β) :
    ∃ g : GL (Fin 2) E,
      g⁻¹ * δ * glGaloisAut 2 σ g ∈ blockParabolicSubgroup borelBlockPartitionTwo E := by
  let N : GL (Fin 2) E := δ * glGaloisAut 2 σ δ
  let A : Matrix (Fin 2) (Fin 2) E := N.val; let D : Matrix (Fin 2) (Fin 2) E := δ.val
  obtain ⟨α₀, hα₀⟩ := hαF; have hσα : σ α = α := hα₀ ▸ σ.commutes α₀
  have hσ2δ : glGaloisAut 2 σ (glGaloisAut 2 σ δ) = δ :=
    Matrix.GeneralLinearGroup.ext fun i j ↦ by simp only [glGaloisAut_apply]; exact congrFun hσ _
  have hAD : A * D = D * A.map σ.toRingHom := by
    have hN_comm : N * δ = δ * glGaloisAut 2 σ N := by dsimp [N]; rw [mul_assoc, map_mul, hσ2δ]
    have hglN : (glGaloisAut 2 σ N).val = A.map σ.toRingHom := by
      ext i j; rw [glGaloisAut_apply, Matrix.map_apply]; rfl
    simpa only [Matrix.GeneralLinearGroup.coe_mul, hglN] using
      congrArg (fun M : GL (Fin 2) E ↦ M.val) hN_comm
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_twisted_eigenvector_fin_two A hαβ htr hdet
  let vσ : Fin 2 → E := fun j ↦ σ (v j); let w : Fin 2 → E := Matrix.mulVec D vσ
  have hv0 : A 0 0 * v 0 + A 0 1 * v 1 = α * v 0 := by
    simpa [mulVec_fin_two] using congrFun hv_eig 0
  have hv1 : A 1 0 * v 0 + A 1 1 * v 1 = α * v 1 := by
    simpa [mulVec_fin_two] using congrFun hv_eig 1
  have hmap_eig : Matrix.mulVec (A.map σ.toRingHom) vσ = α • vσ := by
    ext i; fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change σ (A 0 0) * σ (v 0) + σ (A 0 1) * σ (v 1) = α * σ (v 0)
      have h0 := congrArg σ hv0; rwa [map_add, map_mul, map_mul, map_mul, hσα] at h0
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change σ (A 1 0) * σ (v 0) + σ (A 1 1) * σ (v 1) = α * σ (v 1)
      have h1 := congrArg σ hv1; rwa [map_add, map_mul, map_mul, map_mul, hσα] at h1
  have hw_eig : Matrix.mulVec A w = α • w := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hAD, ← Matrix.mulVec_mulVec, hmap_eig, Matrix.mulVec_smul]
  have hw0 : A 0 0 * w 0 + A 0 1 * w 1 = α * w 0 := by
    simpa [mulVec_fin_two] using congrFun hw_eig 0
  have hw1 : A 1 0 * w 0 + A 1 1 * w 1 = α * w 1 := by
    simpa [mulVec_fin_two] using congrFun hw_eig 1
  have hcollinear : v 0 * w 1 = v 1 * w 0 := by
    let d : E := v 0 * w 1 - v 1 * w 0
    have hd00 : (A 0 0 - α) * d = 0 := by dsimp [d]; linear_combination w 1 * hv0 - v 1 * hw0
    have hd11 : (A 1 1 - α) * d = 0 := by dsimp [d]; linear_combination v 0 * hw1 - w 0 * hv1
    by_contra hd_ne; have hd0 : d ≠ 0 := sub_ne_zero.mpr hd_ne
    have hA00 : A 0 0 = α := sub_eq_zero.mp ((mul_eq_zero.mp hd00).resolve_right hd0)
    have hA11 : A 1 1 = α := sub_eq_zero.mp ((mul_eq_zero.mp hd11).resolve_right hd0)
    have htr' : A 0 0 + A 1 1 = α + β := by rwa [Matrix.trace_fin_two] at htr
    rw [hA00, hA11] at htr'; exact hαβ (add_left_cancel htr')
  have hmul_eq : ∃ g : GL (Fin 2) E, (g⁻¹ * δ * glGaloisAut 2 σ g).val 1 0 = 0 := by
    by_cases hv0_eq : v 0 = 0
    · have hv1_ne : v 1 ≠ 0 := fun hv1_eq ↦ hv_ne (funext fun i ↦ by fin_cases i <;> simp [*])
      have hw0_zero : w 0 = 0 := by
        rw [hv0_eq, zero_mul] at hcollinear
        exact (mul_eq_zero.mp hcollinear.symm).resolve_left hv1_ne
      refine exists_gl2_twisted_lower_zero σ δ v w rfl !![v 0, 1; v 1, 0] !![0, (v 1)⁻¹; 1, 0]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
          hv0_eq, mul_inv_cancel₀ hv1_ne])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
          hv0_eq, inv_mul_cancel₀ hv1_ne]) rfl rfl (by simp [hw0_zero])
    · refine exists_gl2_twisted_lower_zero σ δ v w rfl !![v 0, 0; v 1, 1]
        !![(v 0)⁻¹, 0; -v 1 * (v 0)⁻¹, 1]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
          mul_inv_cancel₀ hv0_eq])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
          mul_assoc, inv_mul_cancel₀ hv0_eq])
        rfl rfl (by
          change (-v 1 * (v 0)⁻¹) * w 0 + 1 * w 1 = 0
          rw [show (-v 1 * (v 0)⁻¹) * w 0 + 1 * w 1 = (v 0)⁻¹ * (v 0 * w 1 - v 1 * w 0) by
            field_simp; ring, hcollinear, sub_self, mul_zero])
  obtain ⟨g, h10⟩ := hmul_eq; exact ⟨g, (mem_borelBlockPartitionTwo_iff _).mpr h10⟩

private lemma int_sq_add_sq_ne_three_mul_sq (d : ℤ) (hd : d ≠ 0) (a b : ℤ) :
    a ^ 2 + b ^ 2 ≠ 3 * d ^ 2 := by
  have h3 : ∀ m : ℤ, (m ^ 2 % 3 = 0 ∧ m = 3 * (m / 3)) ∨ m ^ 2 % 3 = 1 := fun m ↦ by
    have hm : m = 3 * (m / 3) + m % 3 := by omega
    have hsq : m ^ 2 = 3 * (3 * (m / 3) ^ 2 + 2 * (m / 3) * (m % 3)) + (m % 3) ^ 2 := by
      (conv_lhs => rw [hm]); ring
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hr | hr | hr <;>
      rw [hr] at hsq <;> [left; right; right] <;> omega
  have hdesc : ∀ n : ℕ, ∀ d a b : ℤ, d.natAbs = n → d ≠ 0 → a ^ 2 + b ^ 2 ≠ 3 * d ^ 2 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d a b hn hd0 hab
      rcases h3 a with ⟨_, ha_div⟩ | hma <;> rcases h3 b with ⟨_, hb_div⟩ | hmb <;> try omega
      have hd_sq : d ^ 2 = 3 * ((a / 3) ^ 2 + (b / 3) ^ 2) := by
        have : 3 * d ^ 2 = 3 * (3 * ((a / 3) ^ 2 + (b / 3) ^ 2)) := by
          rw [← hab]; (conv_lhs => rw [ha_div, hb_div]); ring
        linarith
      rcases h3 d with ⟨_, hd_div⟩ | hmd <;> [skip; omega]
      have hab1 : (a / 3) ^ 2 + (b / 3) ^ 2 = 3 * (d / 3) ^ 2 := by
        have h1 : a ^ 2 + b ^ 2 = 9 * ((a / 3) ^ 2 + (b / 3) ^ 2) := by
          (conv_lhs => rw [ha_div, hb_div]); ring
        have h2 : 3 * d ^ 2 = 9 * (3 * (d / 3) ^ 2) := by (conv_lhs => rw [hd_div]); ring
        linarith
      exact ih (d / 3).natAbs (by omega) (d / 3) (a / 3) (b / 3) rfl (by omega) hab1
  exact hdesc d.natAbs d a b rfl hd

private lemma rat_sq_add_sq_ne_three (x y : ℚ) : x ^ 2 + y ^ 2 ≠ 3 := by
  intro h
  have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hq : (((x.num * (y.den : ℤ)) ^ 2 + (y.num * (x.den : ℤ)) ^ 2 : ℤ) : ℚ) =
      ((3 * ((x.den : ℤ) * (y.den : ℤ)) ^ 2 : ℤ) : ℚ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [(div_eq_iff hdx).mp (Rat.num_div_den x), (div_eq_iff hdy).mp (Rat.num_div_den y)]
    linear_combination ((x.den : ℚ) * y.den) ^ 2 * h
  exact int_sq_add_sq_ne_three_mul_sq _
    (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz))
    _ _ (Rat.intCast_injective hq)

/-- **Sharp equal-eigenvalue counterexample**: over $E = \mathbb{Q}[i]$
(`QuadraticAlgebra ℚ (-1) 0`) with $\theta = \mathrm{mapEquiv}(\mathrm{star})$,
$\delta_0 = \begin{pmatrix} 0 & 3 \\ 1 & 0 \end{pmatrix}$ satisfies $\delta_0 \theta(\delta_0) =
3 I_2$, yet $\delta_0$ is not $\theta$-twisted conjugate into $B(E)$. -/
theorem not_isTwistedConjugate_borel_gl2_rat_i :
    let E := QuadraticAlgebra ℚ (-1 : ℚ) (0 : ℚ)
    let θ : GL (Fin 2) E ≃* GL (Fin 2) E :=
      Matrix.GeneralLinearGroup.mapEquiv (Fin 2)
        (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := (-1 : ℚ)) (b := (0 : ℚ))).toRingEquiv
    let δ₀ : GL (Fin 2) E :=
      ⟨!![0, 3; 1, 0], !![0, 1; QuadraticAlgebra.C (1 / 3 : ℚ), 0],
        by have h3 : (3 : QuadraticAlgebra ℚ (-1 : ℚ) 0) *
               algebraMap ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0) (3⁻¹ : ℚ) = 1 := by
             rw [← map_ofNat (algebraMap ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0)) 3, ← map_mul]; norm_num
           refine Matrix.ext fun i j ↦ ?_
           fin_cases i <;> fin_cases j <;> dsimp <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h3],
        by have h3 : algebraMap ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0) (3⁻¹ : ℚ) *
               (3 : QuadraticAlgebra ℚ (-1 : ℚ) 0) = 1 := by
             rw [← map_ofNat (algebraMap ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0)) 3, ← map_mul]; norm_num
           refine Matrix.ext fun i j ↦ ?_
           fin_cases i <;> fin_cases j <;> dsimp <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h3]⟩
    (δ₀ * θ δ₀).val = (3 : E) • (1 : Matrix (Fin 2) (Fin 2) E) ∧
      ∀ g : GL (Fin 2) E,
        g⁻¹ * δ₀ * θ g ∉ blockParabolicSubgroup borelBlockPartitionTwo E := by
  extract_lets E θ δ₀
  have hθ_apply : ∀ (g : GL (Fin 2) E) (i j : Fin 2), (θ g).val i j = star (g.val i j) :=
    fun g i j ↦ by
      rw [Matrix.GeneralLinearGroup.coe_mapEquiv_apply]; exact QuadraticAlgebra.starAlgEquiv_apply _
  have hnorm : (δ₀ * θ δ₀).val = (3 : E) • (1 : Matrix (Fin 2) (Fin 2) E) := by
    have hθδ₀ : (θ δ₀ : Matrix (Fin 2) (Fin 2) E) = !![0, 3; 1, 0] := by
      refine Matrix.ext fun i j ↦ ?_; rw [hθ_apply]; fin_cases i <;> fin_cases j <;> simp [δ₀]
    rw [Matrix.GeneralLinearGroup.coe_mul, hθδ₀]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [δ₀, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hnorm, fun g hg ↦ ?_⟩
  have hθ2 : θ^[2] = id := funext fun x ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ by
    change (θ (θ x)).val i j = x.val i j; rw [hθ_apply, hθ_apply, star_star]
  let h : GL (Fin 2) E := g⁻¹ * δ₀ * θ g
  have hN_rhs : (g⁻¹ * twistedNormPow θ 2 δ₀ * g).val =
      (3 : E) • (1 : Matrix (Fin 2) (Fin 2) E) := by
    rw [twistedNormPow_two, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      hnorm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.GeneralLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hθ10 : (θ h).val 1 0 = 0 := by
    rw [hθ_apply, (mem_borelBlockPartitionTwo_iff h).mp hg, star_zero]
  have h00_eq : h.val 0 0 * star (h.val 0 0) = (3 : E) := by
    have h00 : (twistedNormPow θ 2 h).val 0 0 = h.val 0 0 * star (h.val 0 0) := by
      rw [twistedNormPow_two, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hθ10, mul_zero, add_zero, hθ_apply]
    have hval := congrArg (fun M : Matrix (Fin 2) (Fin 2) E ↦ M 0 0)
      ((congrArg (fun x : GL (Fin 2) E ↦ x.val)
        (twistedNormPow_twistedConj_of_iterate_eq_id θ hθ2 g δ₀)).trans hN_rhs)
    rw [h00] at hval
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hval
  have hre := congrArg QuadraticAlgebra.re h00_eq
  change ((h.val 0 0 : QuadraticAlgebra ℚ (-1 : ℚ) (0 : ℚ)) *
    star (h.val 0 0 : QuadraticAlgebra ℚ (-1 : ℚ) (0 : ℚ))).re =
    (3 : QuadraticAlgebra ℚ (-1 : ℚ) (0 : ℚ)).re at hre
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at hre
  have h3re : (3 : QuadraticAlgebra ℚ (-1 : ℚ) (0 : ℚ)).re = 3 := rfl
  rw [h3re] at hre; exact rat_sq_add_sq_ne_three (h.val 0 0).re (h.val 0 0).im (by rw [← hre]; ring)

/-- $\sigma$-twisted regularity of $\delta \in \mathrm{GL}_2(E)$: the twisted norm
$N_2(\delta) = \delta \cdot \sigma(\delta)$ has nonvanishing discriminant
$\mathrm{tr}(N_2(\delta))^2 - 4\det(N_2(\delta)) \neq 0$. -/
def IsGL2TwistedRegular {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) : Prop :=
  (Matrix.trace (δ * glGaloisAut 2 σ δ).val) ^ 2 -
    4 * Matrix.det (δ * glGaloisAut 2 σ δ).val ≠ 0

/-- Unfolding formula for `AutomorphicForm.IsGL2TwistedRegular`. -/
theorem isGL2TwistedRegular_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) :
    IsGL2TwistedRegular σ δ = ((Matrix.trace (δ * glGaloisAut 2 σ δ).val) ^ 2 -
      4 * Matrix.det (δ * glGaloisAut 2 σ δ).val ≠ 0) := by rfl

/-- Equivalence characterization for `AutomorphicForm.IsGL2TwistedRegular`. -/
theorem isGL2TwistedRegular_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) :
    IsGL2TwistedRegular σ δ ↔ (Matrix.trace (δ * glGaloisAut 2 σ δ).val) ^ 2 -
      4 * Matrix.det (δ * glGaloisAut 2 σ δ).val ≠ 0 := by rfl

/-- $\sigma$-twisted ellipticity of $\delta \in \mathrm{GL}_2(E)$ over $F$: the characteristic
polynomial $X^2 - \mathrm{tr}(N_2(\delta)) X + \det(N_2(\delta))$ has no root in $F$. -/
def IsGL2TwistedElliptic {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) : Prop :=
  ∀ x : F, (algebraMap F E x) ^ 2 -
    Matrix.trace (δ * glGaloisAut 2 σ δ).val * (algebraMap F E x) +
    Matrix.det (δ * glGaloisAut 2 σ δ).val ≠ 0

/-- Unfolding formula for `AutomorphicForm.IsGL2TwistedElliptic`. -/
theorem isGL2TwistedElliptic_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) :
    IsGL2TwistedElliptic σ δ = (∀ x : F, (algebraMap F E x) ^ 2 -
      Matrix.trace (δ * glGaloisAut 2 σ δ).val * (algebraMap F E x) +
      Matrix.det (δ * glGaloisAut 2 σ δ).val ≠ 0) := by rfl

/-- Equivalence characterization for `AutomorphicForm.IsGL2TwistedElliptic`. -/
theorem isGL2TwistedElliptic_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) :
    IsGL2TwistedElliptic σ δ ↔ ∀ x : F, (algebraMap F E x) ^ 2 -
      Matrix.trace (δ * glGaloisAut 2 σ δ).val * (algebraMap F E x) +
      Matrix.det (δ * glGaloisAut 2 σ δ).val ≠ 0 := by rfl

/-- The identity matrix $1 \in \mathrm{GL}_2(E)$ is never $\sigma$-twisted regular. -/
theorem not_isGL2TwistedRegular_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : ¬ IsGL2TwistedRegular σ (1 : GL (Fin 2) E) := by
  rw [isGL2TwistedRegular_iff, map_one, mul_one, Matrix.GeneralLinearGroup.coe_one,
    Matrix.trace_one, Fintype.card_fin, Matrix.det_one]
  norm_num

/-- Any $\delta \in \mathrm{GL}_2(E)$ with scalar twisted norm $N_2(\delta) = a I_2$ fails to be
$\sigma$-twisted regular. -/
theorem not_isGL2TwistedRegular_of_norm_scalar {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E) {a : E}
    (h : (δ * glGaloisAut 2 σ δ).val = a • (1 : Matrix (Fin 2) (Fin 2) E)) :
    ¬ IsGL2TwistedRegular σ δ := by
  rw [isGL2TwistedRegular_iff, h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  intro hne; apply hne; ring

/-- Any $\delta \in \mathrm{GL}_2(E)$ whose twisted norm $N_2(\delta)$ is upper-triangular
unipotent fails to be $\sigma$-twisted regular. -/
theorem not_isGL2TwistedRegular_of_norm_unipotent {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (δ : GL (Fin 2) E)
    (h : δ * glGaloisAut 2 σ δ ∈ blockUnipotentSubgroup borelBlockPartitionTwo E) :
    ¬ IsGL2TwistedRegular σ δ := by
  rw [mem_blockUnipotentSubgroup_iff] at h
  have h00 : (δ * glGaloisAut 2 σ δ).val 0 0 = 1 := h.1 0 0 (by rw [borelBlockPartitionTwo_blockOf])
  have h11 : (δ * glGaloisAut 2 σ δ).val 1 1 = 1 := h.1 1 1 (by rw [borelBlockPartitionTwo_blockOf])
  have h10 : (δ * glGaloisAut 2 σ δ).val 1 0 = 0 :=
    h.2.1 1 0 (by rw [borelBlockPartitionTwo_blockOf]; decide)
  rw [isGL2TwistedRegular_iff, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h11, h10]
  intro hne; apply hne; ring

private lemma trace_det_norm_twistedConj {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id) (g δ : GL (Fin 2) E) :
    let δ' := g⁻¹ * δ * glGaloisAut 2 σ g
    Matrix.trace (δ' * glGaloisAut 2 σ δ').val = Matrix.trace (δ * glGaloisAut 2 σ δ).val ∧
      Matrix.det (δ' * glGaloisAut 2 σ δ').val = Matrix.det (δ * glGaloisAut 2 σ δ).val := by
  intro δ'
  have hθ2 : (glGaloisAut 2 σ)^[2] = id := funext fun x ↦ Matrix.GeneralLinearGroup.ext fun i j ↦
    by simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq,
      glGaloisAut_apply]; exact congrFun hσ _
  have hN : (δ' * glGaloisAut 2 σ δ').val =
      (g⁻¹).val * (δ * glGaloisAut 2 σ δ).val * g.val := by
    rw [← twistedNormPow_two (glGaloisAut 2 σ) δ',
      twistedNormPow_twistedConj_of_iterate_eq_id (glGaloisAut 2 σ) hθ2 g δ,
      twistedNormPow_two (glGaloisAut 2 σ) δ, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul]
  refine ⟨?_, ?_⟩
  · rw [hN, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, one_mul]
  · rw [hN, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
      Matrix.det_one, one_mul]

/-- Invariance of `AutomorphicForm.IsGL2TwistedRegular` under $\sigma$-twisted conjugation
when $\sigma^2 = \mathrm{id}$. -/
theorem isGL2TwistedRegular_twistedConj_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id) (g δ : GL (Fin 2) E) :
    IsGL2TwistedRegular σ (g⁻¹ * δ * glGaloisAut 2 σ g) ↔ IsGL2TwistedRegular σ δ := by
  obtain ⟨htr, hdet⟩ := trace_det_norm_twistedConj σ hσ g δ
  rw [isGL2TwistedRegular_iff, isGL2TwistedRegular_iff, htr, hdet]

/-- Invariance of `AutomorphicForm.IsGL2TwistedElliptic` under $\sigma$-twisted conjugation
when $\sigma^2 = \mathrm{id}$. -/
theorem isGL2TwistedElliptic_twistedConj_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id) (g δ : GL (Fin 2) E) :
    IsGL2TwistedElliptic σ (g⁻¹ * δ * glGaloisAut 2 σ g) ↔ IsGL2TwistedElliptic σ δ := by
  obtain ⟨htr, hdet⟩ := trace_det_norm_twistedConj σ hσ g δ
  rw [isGL2TwistedElliptic_iff, isGL2TwistedElliptic_iff, htr, hdet]

/-- When $\sigma^2 = \mathrm{id}$ and the fixed field of $\sigma$ is $F$, any Borel matrix
$\delta \in B(E)$ fails to be $\sigma$-twisted elliptic. -/
theorem not_isGL2TwistedElliptic_of_mem_borel {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (hfix : ∀ y : E, σ y = y → y ∈ Set.range (algebraMap F E))
    {δ : GL (Fin 2) E} (hδ : δ ∈ blockParabolicSubgroup borelBlockPartitionTwo E) :
    ¬ IsGL2TwistedElliptic σ δ := by
  let N : GL (Fin 2) E := δ * glGaloisAut 2 σ δ
  have hδ10 : δ.val 1 0 = 0 := (mem_borelBlockPartitionTwo_iff δ).mp hδ
  have hθδ10 : (glGaloisAut 2 σ δ).val 1 0 = 0 := by rw [glGaloisAut_apply, hδ10, map_zero]
  have hN10 : N.val 1 0 = 0 := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hδ10, hθδ10,
      zero_mul, mul_zero, add_zero]
  have hN00 : N.val 0 0 = δ.val 0 0 * σ (δ.val 0 0) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hθδ10, mul_zero,
      add_zero, glGaloisAut_apply]
  have hσN00 : σ (N.val 0 0) = N.val 0 0 := by
    rw [hN00, map_mul, show σ (σ (δ.val 0 0)) = δ.val 0 0 from congrFun hσ _, mul_comm]
  obtain ⟨x, hx⟩ := hfix (N.val 0 0) hσN00
  intro hell
  apply hell x
  rw [hx, Matrix.trace_fin_two, Matrix.det_fin_two, hN10, mul_zero, sub_zero]
  ring

/-- When $\sigma^2 = \mathrm{id}$ and the fixed field of $\sigma$ is $F$, no $\sigma$-twisted
conjugate of $B(E)$ is $\sigma$-twisted elliptic. -/
theorem not_isGL2TwistedElliptic_of_twistedConj_borel {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (hfix : ∀ y : E, σ y = y → y ∈ Set.range (algebraMap F E))
    {δ : GL (Fin 2) E}
    (hB : ∃ g : GL (Fin 2) E,
      g⁻¹ * δ * glGaloisAut 2 σ g ∈ blockParabolicSubgroup borelBlockPartitionTwo E) :
    ¬ IsGL2TwistedElliptic σ δ := by
  obtain ⟨g, hg⟩ := hB
  rw [← isGL2TwistedElliptic_twistedConj_iff σ hσ g δ]
  exact not_isGL2TwistedElliptic_of_mem_borel σ hσ hfix hg

/-- A Galois fixed point coming from $B(F) \le \mathrm{GL}_2(F)$ fails to be $\sigma$-twisted
elliptic in $\mathrm{GL}_2(E)$ for any $\sigma \in \mathrm{Aut}_F(E)$. -/
theorem not_isGL2TwistedElliptic_of_mem_borel_fixed {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) {δ₀ : GL (Fin 2) F}
    (hδ₀ : δ₀ ∈ blockParabolicSubgroup borelBlockPartitionTwo F) :
    ¬ IsGL2TwistedElliptic σ (Matrix.GeneralLinearGroup.map (algebraMap F E) δ₀) := by
  let δ := Matrix.GeneralLinearGroup.map (algebraMap F E) δ₀
  have hfixδ : glGaloisAut 2 σ δ = δ := Matrix.GeneralLinearGroup.ext fun i j ↦ by
    rw [glGaloisAut_apply]
    change σ (algebraMap F E (δ₀.val i j)) = algebraMap F E (δ₀.val i j)
    exact σ.commutes _
  have hδ10 : δ.val 1 0 = 0 := by
    change algebraMap F E (δ₀.val 1 0) = 0
    rw [(mem_borelBlockPartitionTwo_iff δ₀).mp hδ₀, map_zero]
  let N := δ * glGaloisAut 2 σ δ
  have hN10 : N.val 1 0 = 0 := by
    rw [show N = δ * δ from by dsimp [N]; rw [hfixδ], Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, hδ10, mul_zero, zero_mul, add_zero]
  have hN00 : N.val 0 0 = algebraMap F E (δ₀.val 0 0 ^ 2) := by
    rw [show N = δ * δ from by dsimp [N]; rw [hfixδ], Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, hδ10, mul_zero, add_zero]
    change algebraMap F E (δ₀.val 0 0) * algebraMap F E (δ₀.val 0 0) = _
    rw [← map_mul, sq]
  intro hell
  apply hell (δ₀.val 0 0 ^ 2)
  change (algebraMap F E (δ₀.val 0 0 ^ 2)) ^ 2 -
    Matrix.trace N.val * algebraMap F E (δ₀.val 0 0 ^ 2) + Matrix.det N.val = 0
  rw [← hN00, Matrix.trace_fin_two, Matrix.det_fin_two, hN10, mul_zero, sub_zero]
  ring

/-- **Rank-Two Twisted Elliptic-Parabolic Dichotomy**: for a regular element
$\delta \in \mathrm{GL}_2(E)$ relative to an involution $\sigma$ with fixed field $F$, $\delta$
fails to be $\sigma$-twisted elliptic if and only if $\delta$ is $\sigma$-twisted conjugate into
$B(E)$; hence every $\sigma$-twisted regular element is either $\sigma$-twisted elliptic or
$\sigma$-twisted conjugate into $B(E)$. -/
theorem gl2_twistedDichotomy_regular {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (hfix : ∀ y : E, σ y = y → y ∈ Set.range (algebraMap F E))
    (δ : GL (Fin 2) E) (hreg : IsGL2TwistedRegular σ δ) :
    (¬ IsGL2TwistedElliptic σ δ ↔ ∃ g : GL (Fin 2) E,
      g⁻¹ * δ * glGaloisAut 2 σ g ∈ blockParabolicSubgroup borelBlockPartitionTwo E) ∧
    (IsGL2TwistedElliptic σ δ ∨ ∃ g : GL (Fin 2) E,
      g⁻¹ * δ * glGaloisAut 2 σ g ∈ blockParabolicSubgroup borelBlockPartitionTwo E) := by
  have hiff : ¬ IsGL2TwistedElliptic σ δ ↔ ∃ g : GL (Fin 2) E,
      g⁻¹ * δ * glGaloisAut 2 σ g ∈ blockParabolicSubgroup borelBlockPartitionTwo E := by
    refine ⟨fun hnot ↦ ?_, not_isGL2TwistedElliptic_of_twistedConj_borel σ hσ hfix⟩
    rw [isGL2TwistedElliptic_iff] at hnot
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    let α : E := algebraMap F E x
    let tr : E := Matrix.trace (δ * glGaloisAut 2 σ δ).val
    let det : E := Matrix.det (δ * glGaloisAut 2 σ δ).val
    let β : E := tr - α
    have htr : tr = α + β := by dsimp [β]; ring
    have hdet : det = α * β := by
      dsimp only [α, tr, det, β]; linear_combination hx
    have hαβ : α ≠ β := by
      intro h
      rw [isGL2TwistedRegular_iff] at hreg
      apply hreg
      change tr ^ 2 - 4 * det = 0
      rw [htr, hdet, h]
      ring
    exact exists_twistedConj_borel_of_norm_distinct_eigenvalues σ hσ δ hαβ ⟨x, rfl⟩ htr hdet
  refine ⟨hiff, ?_⟩
  by_cases hell : IsGL2TwistedElliptic σ δ
  · exact Or.inl hell
  · exact Or.inr (hiff.mp hell)

/-- Untwisted specialization of `AutomorphicForm.IsGL2TwistedElliptic` at $\sigma = \mathrm{id}$:
$\delta \in \mathrm{GL}_2(F)$ is $\mathrm{id}$-twisted elliptic if and only if the characteristic
polynomial of $\delta^2$ has no root in $F$ (matching irreducible ellipticity of $\delta^2$). -/
theorem isGL2TwistedElliptic_id_iff {F : Type*} [Field F] (δ : GL (Fin 2) F) :
    IsGL2TwistedElliptic (AlgEquiv.refl : F ≃ₐ[F] F) δ ↔
      ∀ x : F, x ^ 2 - Matrix.trace (δ ^ 2).val * x + Matrix.det (δ ^ 2).val ≠ 0 := by
  have hid : glGaloisAut 2 (AlgEquiv.refl : F ≃ₐ[F] F) δ = δ :=
    Matrix.GeneralLinearGroup.ext fun _ _ ↦ by rw [glGaloisAut_apply]; rfl
  rw [isGL2TwistedElliptic_iff, hid, ← sq]
  rfl

end GL2TwistedNormReducibility

/-! ### 2. Iwasawa Height Product Laws and Siegel-Cusp Borel Reduction / Vanishing -/

section GL2SiegelCuspBorel

private lemma upperTriGL2_mul_one_entry {F : Type*} [CommRing F] (z x₀ y : F)
    (M : Matrix (Fin 2) (Fin 2) F) (j : Fin 2) :
    (upperTriGL2 (z * y) (z * x₀) z * M) 1 j = z * M 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, upperTriGL2_one_zero, upperTriGL2_one_one,
    zero_mul, zero_add]

/-- Local Iwasawa height left-multiplication law for upper-triangular matrices:
$H_w(v, \mathrm{upperTriGL2}(z y, z x_0, z) \cdot M) = v(y)\,H_w(v, M)$ when $v(z) > 0$. -/
theorem localHeight_upperTriGL2_mul {F : Type*} [CommRing F] (isArch : Bool) (v : F → ℝ)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (z x₀ y : F) (hz : 0 < v z)
    (M : Matrix (Fin 2) (Fin 2) F) :
    localHeight isArch v (upperTriGL2 (z * y) (z * x₀) z * M) = v y * localHeight isArch v M := by
  have hdet : v (upperTriGL2 (z * y) (z * x₀) z * M).det = v z ^ 2 * (v y * v M.det) := by
    rw [Matrix.det_mul, hvmul, det_upperTriGL2, hvmul, hvmul]; ring
  have hz2 : v z ^ 2 ≠ 0 := pow_ne_zero 2 hz.ne'
  cases isArch
  · have hnorm : bottomRowNormNonarch v (upperTriGL2 (z * y) (z * x₀) z * M) =
        v z * bottomRowNormNonarch v M := by
      rw [bottomRowNormNonarch_def, bottomRowNormNonarch_def, upperTriGL2_mul_one_entry,
        upperTriGL2_mul_one_entry, hvmul, hvmul, ← mul_max_of_nonneg _ _ hz.le]
    rw [localHeight_false, localHeight_false, localHeightNonarch_def, localHeightNonarch_def,
      hdet, hnorm, mul_pow, mul_div_mul_left _ _ hz2, mul_div_assoc]
  · have hnorm : bottomRowNormSqArch v (upperTriGL2 (z * y) (z * x₀) z * M) =
        v z ^ 2 * bottomRowNormSqArch v M := by
      rw [bottomRowNormSqArch_def, bottomRowNormSqArch_def, upperTriGL2_mul_one_entry,
        upperTriGL2_mul_one_entry, hvmul, hvmul]; ring
    rw [localHeight_true, localHeight_true, localHeightArch_def, localHeightArch_def,
      hdet, hnorm, mul_div_mul_left _ _ hz2, mul_div_assoc]

/-- Local Iwasawa height left-multiplication law in Iwasawa coordinates:
$H_w(v, \mathrm{Iw}(z, x_0, y, k) \cdot c) = v(y)\,H_w(v, k \cdot c)$ when $v(z) > 0$. -/
theorem localHeight_iwasawaMatrix_mul {F : Type*} [CommRing F] (isArch : Bool) (v : F → ℝ)
    (hvmul : ∀ r s : F, v (r * s) = v r * v s) (z x₀ y : F) (hz : 0 < v z)
    (k c : Matrix (Fin 2) (Fin 2) F) :
    localHeight isArch v (iwasawaMatrix z x₀ y k * c) = v y * localHeight isArch v (k * c) := by
  rw [iwasawaMatrix_def, mul_assoc, localHeight_upperTriGL2_mul isArch v hvmul z x₀ y hz (k * c)]

/-- Global Iwasawa height left-multiplication product law:
$H_S(\mathrm{Iw}(z, x_0, y, k) \cdot c) = H_S(\mathrm{Iw}(z, x_0, y, k)) \cdot H_S(k \cdot c)$. -/
theorem globalHeight_iwasawa_mul_eq {Place F : Type*} [CommRing F] (S : Finset Place)
    (isArch : Place → Bool) (v : Place → F → ℝ) (hv0 : ∀ w ∈ S, v w 0 = 0)
    (hvmul : ∀ w ∈ S, ∀ r s : F, v w (r * s) = v w r * v w s) (z x₀ y : Place → F)
    (hz : ∀ w ∈ S, 0 < v w (z w)) (k c : Place → Matrix (Fin 2) (Fin 2) F)
    (hk : ∀ w ∈ S, if isArch w then IsArchCompactPreserve (v w) (k w)
      else IsNonarchCompactPreserve (v w) (k w)) :
    globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x₀ w) (y w) (k w) * c w) =
      globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x₀ w) (y w) (k w)) *
        globalHeight S isArch v (fun w ↦ k w * c w) := by
  simp only [globalHeight_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  rw [localHeight_iwasawaMatrix_mul (isArch w) (v w) (hvmul w hw) (z w) (x₀ w) (y w) (hz w hw),
    localHeight_iwasawaMatrix (isArch w) (v w) (hv0 w hw) (hvmul w hw) (z w) (x₀ w) (y w)
      (hz w hw) (hk w hw)]

private lemma globalHeight_mul_nonBorel_le_inv_of_le {Place F : Type*} [CommRing F]
    (S : Finset Place) (isArch : Place → Bool) (v : Place → F → ℝ)
    (hv0 : ∀ w ∈ S, v w 0 = 0) (hv_nonneg : ∀ w ∈ S, ∀ r : F, 0 ≤ v w r)
    (hvmul : ∀ w ∈ S, ∀ r s : F, v w (r * s) = v w r * v w s)
    (γ : Matrix (Fin 2) (Fin 2) F) (z x y : Place → F) (hz : ∀ w ∈ S, 0 < v w (z w))
    (hy : ∀ w ∈ S, 0 < v w (y w)) (k : Place → Matrix (Fin 2) (Fin 2) F)
    (hk : ∀ w ∈ S, if isArch w then IsArchCompactPreserve (v w) (k w)
      else IsNonarchCompactPreserve (v w) (k w))
    (h_det_le : ∏ w ∈ S, v w γ.det ≤ 1) (h_c_ge : 1 ≤ ∏ w ∈ S, v w (γ 1 0)) :
    globalHeight S isArch v (fun w ↦ γ * iwasawaMatrix (z w) (x w) (y w) (k w)) ≤
      (globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x w) (y w) (k w)))⁻¹ := by
  have hc : ∀ w ∈ S, 0 < v w (γ 1 0) := fun w hw ↦
    lt_of_le_of_ne (hv_nonneg w hw _) fun h0 ↦ by
      have : ∏ u ∈ S, v u (γ 1 0) = 0 := Finset.prod_eq_zero (M₀ := ℝ) hw h0.symm; linarith
  have hstep : globalHeight S isArch v (fun w ↦ γ * iwasawaMatrix (z w) (x w) (y w) (k w)) ≤
      (∏ w ∈ S, v w γ.det) * ((∏ w ∈ S, v w (γ 1 0)) ^ 2)⁻¹ *
        (globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x w) (y w) (k w)))⁻¹ := by
    calc globalHeight S isArch v (fun w ↦ γ * iwasawaMatrix (z w) (x w) (y w) (k w)) ≤
          ∏ w ∈ S, (v w γ.det * (v w (γ 1 0) ^ 2)⁻¹ * (v w (y w))⁻¹) := by
          rw [globalHeight_def]; gcongr with w hw
          · intro w hw; cases isArch w
            · exact div_nonneg (hv_nonneg w hw _) (sq_nonneg _)
            · exact div_nonneg (hv_nonneg w hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
          · exact localHeight_mul_le_inv (isArch w) (v w) (hv_nonneg w hw) (hvmul w hw) γ
              (hc w hw) (z w) (x w) (y w) (hz w hw) (hy w hw) (hk w hw)
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
            Finset.prod_pow, globalHeight_def, ← Finset.prod_inv_distrib]
          congr 1; exact Finset.prod_congr rfl fun w hw ↦ congrArg Inv.inv
            (localHeight_iwasawaMatrix (isArch w) (v w) (hv0 w hw) (hvmul w hw)
              (z w) (x w) (y w) (hz w hw) (hk w hw)).symm
  have h_prod_le : (∏ w ∈ S, v w γ.det) * ((∏ w ∈ S, v w (γ 1 0)) ^ 2)⁻¹ ≤ 1 :=
    (mul_le_mul h_det_le (inv_le_one_of_one_le₀ (one_le_pow₀ h_c_ge))
      (inv_nonneg.mpr (sq_nonneg _)) zero_le_one).trans_eq (one_mul 1)
  have hH_inv_nonneg : 0 ≤
      (globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x w) (y w) (k w)))⁻¹ := by
    rw [globalHeight_def, inv_nonneg]
    exact Finset.prod_nonneg fun w hw ↦ by
      rw [localHeight_iwasawaMatrix (isArch w) (v w) (hv0 w hw) (hvmul w hw)
        (z w) (x w) (y w) (hz w hw) (hk w hw)]; exact (hy w hw).le
  exact hstep.trans (mul_le_of_le_one_left hH_inv_nonneg h_prod_le)

section CuspKernel

variable {Place F : Type*} [CommRing F]
  (S : Finset Place) (isArch : Place → Bool) (v : Place → F → ℝ)
  (hv0 : ∀ w ∈ S, v w 0 = 0) (hv_nonneg : ∀ w ∈ S, ∀ r : F, 0 ≤ v w r)
  (hvmul : ∀ w ∈ S, ∀ r s : F, v w (r * s) = v w r * v w s)
  (z x₀ y : Place → F) (hz : ∀ w ∈ S, 0 < v w (z w)) (hy : ∀ w ∈ S, 0 < v w (y w))
  (k : Place → Matrix (Fin 2) (Fin 2) F)
  (hk : ∀ w ∈ S, if isArch w then IsArchCompactPreserve (v w) (k w)
    else IsNonarchCompactPreserve (v w) (k w))
  (z' x₀' y' : Place → F) (hz' : ∀ w ∈ S, 0 < v w (z' w)) (hy' : ∀ w ∈ S, 0 < v w (y' w))
  (k' : Place → Matrix (Fin 2) (Fin 2) F)
  (hk' : ∀ w ∈ S, if isArch w then IsArchCompactPreserve (v w) (k' w)
    else IsNonarchCompactPreserve (v w) (k' w))

include S isArch v hv0 hv_nonneg hvmul z x₀ y hz hy k hk z' x₀' y' hz' hy' k' hk'

private lemma gl2_nonBorel_height_cusp_bound_of_le
    (γ : GL (Fin 2) F) (hγ : γ ∉ blockParabolicSubgroup borelBlockPartitionTwo F)
    (h_det_le : ∏ w ∈ S, v w γ.val.det ≤ 1)
    (h_c_ge : γ.val 1 0 ≠ 0 → 1 ≤ ∏ w ∈ S, v w (γ.val 1 0))
    (x : Place → GL (Fin 2) F) (θ : (Place → GL (Fin 2) F) ≃* (Place → GL (Fin 2) F))
    (hx_iw : ∀ w ∈ S, (x w).val = iwasawaMatrix (z w) (x₀ w) (y w) (k w))
    (hθx_iw : ∀ w ∈ S, (θ x w).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w))
    (hθ_height : globalHeight S isArch v (fun w ↦ (θ x w).val) =
      globalHeight S isArch v (fun w ↦ (x w).val)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc_bound : c₀ ≤ globalHeight S isArch v
      (fun w ↦ k w * (((x w)⁻¹).val * γ.val * (θ x w).val))) :
    globalHeight S isArch v (fun w ↦ (x w).val) ^ 2 ≤ c₀⁻¹ := by
  let Hx := globalHeight S isArch v (fun w ↦ (x w).val)
  let c : Place → Matrix (Fin 2) (Fin 2) F := fun w ↦ ((x w)⁻¹).val * γ.val * (θ x w).val
  have hHx_eq : Hx = globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x₀ w) (y w) (k w)) :=
    Finset.prod_congr rfl fun w hw ↦ by dsimp only; rw [hx_iw w hw]
  have hHx_pos : 0 < Hx := by
    rw [hHx_eq, globalHeight_def]; exact Finset.prod_pos fun w hw ↦ by
      rw [localHeight_iwasawaMatrix (isArch w) (v w) (hv0 w hw) (hvmul w hw)
        (z w) (x₀ w) (y w) (hz w hw) (hk w hw)]; exact hy w hw
  have hHθx_eq : globalHeight S isArch v (fun w ↦ iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w)) =
      Hx := (Finset.prod_congr rfl fun w hw ↦ by dsimp only; rw [← hθx_iw w hw]).trans hθ_height
  have h_lhs : Hx * c₀ ≤ globalHeight S isArch v (fun w ↦ (x w).val * c w) := by
    have h1 : globalHeight S isArch v (fun w ↦ (x w).val * c w) =
        globalHeight S isArch v (fun w ↦ iwasawaMatrix (z w) (x₀ w) (y w) (k w) * c w) :=
      Finset.prod_congr rfl fun w hw ↦ by dsimp only; rw [hx_iw w hw]
    rw [h1, globalHeight_iwasawa_mul_eq S isArch v hv0 hvmul z x₀ y hz k c hk, ← hHx_eq]
    exact mul_le_mul_of_nonneg_left hc_bound hHx_pos.le
  have h_id : globalHeight S isArch v (fun w ↦ (x w).val * c w) =
      globalHeight S isArch v (fun w ↦ γ.val * iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w)) :=
    Finset.prod_congr rfl fun w hw ↦ by
      have hxc : (x w).val * c w = γ.val * (θ x w).val := by
        dsimp [c]; rw [← mul_assoc, ← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, one_mul]
      dsimp only; rw [hxc, hθx_iw w hw]
  have h_rhs : globalHeight S isArch v
      (fun w ↦ γ.val * iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w)) ≤ Hx⁻¹ := by
    rw [← hHθx_eq]
    exact globalHeight_mul_nonBorel_le_inv_of_le S isArch v hv0 hv_nonneg hvmul γ.val
      z' x₀' y' hz' hy' k' hk' h_det_le (h_c_ge ((mem_borelBlockPartitionTwo_iff γ).not.mp hγ))
  have hsq : Hx ^ 2 * c₀ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (h_lhs.trans (h_id ▸ h_rhs)) hHx_pos.le,
      mul_inv_cancel₀ hHx_pos.ne']
  rw [inv_eq_one_div]; exact (le_div_iff₀ hc₀).mpr hsq

/-- **Siegel-cusp non-Borel height bound**: for $\gamma \notin B(F)$ obeying Artin's product
formulas $\prod_{w \in S} v_w(\det \gamma) = 1$ and $\prod_{w \in S} v_w(\gamma_{1, 0}) = 1$, if
$c_w = x_w^{-1} \gamma \theta(x)_w$ satisfies $0 < c_0 \le H_S(k \cdot c)$ and $H_S(\theta x) =
H_S(x)$, then $H_S(x)^2 \le c_0^{-1}$. -/
theorem gl2_nonBorel_height_cusp_bound
    (γ : GL (Fin 2) F) (hγ : γ ∉ blockParabolicSubgroup borelBlockPartitionTwo F)
    (h_artin_det : ∏ w ∈ S, v w γ.val.det = 1)
    (h_artin_c : γ.val 1 0 ≠ 0 → ∏ w ∈ S, v w (γ.val 1 0) = 1)
    (x : Place → GL (Fin 2) F) (θ : (Place → GL (Fin 2) F) ≃* (Place → GL (Fin 2) F))
    (hx_iw : ∀ w ∈ S, (x w).val = iwasawaMatrix (z w) (x₀ w) (y w) (k w))
    (hθx_iw : ∀ w ∈ S, (θ x w).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w))
    (hθ_height : globalHeight S isArch v (fun w ↦ (θ x w).val) =
      globalHeight S isArch v (fun w ↦ (x w).val)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc_bound : c₀ ≤ globalHeight S isArch v
      (fun w ↦ k w * (((x w)⁻¹).val * γ.val * (θ x w).val))) :
    globalHeight S isArch v (fun w ↦ (x w).val) ^ 2 ≤ c₀⁻¹ :=
  gl2_nonBorel_height_cusp_bound_of_le S isArch v hv0 hv_nonneg hvmul z x₀ y hz hy k hk
    z' x₀' y' hz' hy' k' hk' γ hγ (le_of_eq h_artin_det) (fun h ↦ ge_of_eq (h_artin_c h))
    x θ hx_iw hθx_iw hθ_height hc₀ hc_bound

/-- **Contrapositive Siegel-cusp Borel reduction**: in the cusp $c_0^{-1} < H_S(x)^2$, every
$\gamma \in \mathrm{GL}_2(F)$ satisfying the height lower bound on $x^{-1}\gamma\theta(x)$ lies in
$B(F)$. -/
theorem gl2_mem_borel_of_height_cusp
    (γ : GL (Fin 2) F) (h_artin_det : ∏ w ∈ S, v w γ.val.det = 1)
    (h_artin_c : γ.val 1 0 ≠ 0 → ∏ w ∈ S, v w (γ.val 1 0) = 1)
    (x : Place → GL (Fin 2) F) (θ : (Place → GL (Fin 2) F) ≃* (Place → GL (Fin 2) F))
    (hx_iw : ∀ w ∈ S, (x w).val = iwasawaMatrix (z w) (x₀ w) (y w) (k w))
    (hθx_iw : ∀ w ∈ S, (θ x w).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w))
    (hθ_height : globalHeight S isArch v (fun w ↦ (θ x w).val) =
      globalHeight S isArch v (fun w ↦ (x w).val)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc_bound : c₀ ≤ globalHeight S isArch v
      (fun w ↦ k w * (((x w)⁻¹).val * γ.val * (θ x w).val)))
    (h_cusp : c₀⁻¹ < globalHeight S isArch v (fun w ↦ (x w).val) ^ 2) :
    γ ∈ blockParabolicSubgroup borelBlockPartitionTwo F := by
  by_contra hγ
  linarith [gl2_nonBorel_height_cusp_bound S isArch v hv0 hv_nonneg hvmul z x₀ y hz hy k hk
    z' x₀' y' hz' hy' k' hk' γ hγ h_artin_det h_artin_c x θ hx_iw hθx_iw hθ_height hc₀ hc_bound]

/-- **Siegel-cusp Borel reduction of the twisted automorphic kernel**: for $\Gamma \le
\mathrm{GL}_2(F)$, $\theta$, and $f$ bounded below on its support by $c_0 > 0$ via
$H_S(k \cdot g) \ge c_0$, at $x$ with $c_0^{-1} < H_S(x)^2$ and $H_S(\theta x) = H_S(x)$,
$K_{f,\theta}(x, x)$ reduces to $\Gamma \cap B(F)$. -/
theorem gl2_twistedKernel_eq_borel_sum_of_siegel_cusp
    (Γ : Subgroup (GL (Fin 2) F)) (θ : GL (Fin 2) F ≃* GL (Fin 2) F)
    (h_det : ∀ γ : Γ, ∏ w ∈ S, v w (γ : GL (Fin 2) F).val.det ≤ 1)
    (h_c : ∀ γ : Γ, (γ : GL (Fin 2) F).val 1 0 ≠ 0 →
      1 ≤ ∏ w ∈ S, v w ((γ : GL (Fin 2) F).val 1 0))
    (f : GL (Fin 2) F → ℂ) (x : GL (Fin 2) F)
    (hx_iw : ∀ w ∈ S, x.val = iwasawaMatrix (z w) (x₀ w) (y w) (k w))
    (hθx_iw : ∀ w ∈ S, (θ x).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w))
    (hθ_height : globalHeight S isArch v (fun _ ↦ (θ x).val) =
      globalHeight S isArch v (fun _ ↦ x.val)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf_supp : ∀ g : GL (Fin 2) F, f g ≠ 0 → c₀ ≤ globalHeight S isArch v (fun w ↦ k w * g.val))
    (h_cusp : c₀⁻¹ < globalHeight S isArch v (fun _ ↦ x.val) ^ 2) :
    twistedAutomorphicKernel Γ θ f x x =
      ∑' γ : {γ : Γ // (γ : GL (Fin 2) F) ∈ blockParabolicSubgroup borelBlockPartitionTwo F},
        f (x⁻¹ * ((γ : Γ) : GL (Fin 2) F) * θ x) := by
  let B_sub : Set Γ :=
    {γ : Γ | (γ : GL (Fin 2) F) ∈ blockParabolicSubgroup borelBlockPartitionTwo F}
  let g : Γ → ℂ := fun γ ↦ f (x⁻¹ * (γ : GL (Fin 2) F) * θ x)
  have hvanish : ∀ γ : Γ, γ ∉ B_sub → g γ = 0 := fun γ hγ ↦ by
    by_contra hne
    let θ_pi : (Place → GL (Fin 2) F) ≃* (Place → GL (Fin 2) F) := MulEquiv.piCongrRight fun _ ↦ θ
    have hbound' : c₀ ≤ globalHeight S isArch v
        (fun w ↦ k w * (((x⁻¹).val * (γ : GL (Fin 2) F).val * (θ_pi (fun _ ↦ x) w).val))) := by
      simpa [θ_pi, Matrix.GeneralLinearGroup.coe_mul] using hf_supp _ hne
    linarith [gl2_nonBorel_height_cusp_bound_of_le S isArch v hv0 hv_nonneg hvmul z x₀ y hz hy k hk
      z' x₀' y' hz' hy' k' hk' (γ : GL (Fin 2) F) hγ (h_det γ) (h_c γ) (fun _ ↦ x) θ_pi
      hx_iw (fun w hw ↦ hθx_iw w hw) hθ_height hc₀ hbound']
  have hind : B_sub.indicator g = g :=
    Set.indicator_eq_self.mpr fun γ hγ ↦ by by_contra hnot; exact hγ (hvanish γ hnot)
  rw [twistedAutomorphicKernel_def]; change ∑' γ : Γ, g γ = ∑' γ : B_sub, g (γ : Γ)
  rw [tsum_subtype B_sub g, hind]

/-- **Siegel-cusp elliptic vanishing of the twisted automorphic kernel**: if $f$ vanishes on all
$\theta$-twisted conjugates of $B(F)$, then $K_{f,\theta}(x, x) = 0$ in the cusp
$c_0^{-1} < H_S(x)^2$. -/
theorem gl2_twistedKernel_eq_zero_of_siegel_cusp_of_elliptic
    (Γ : Subgroup (GL (Fin 2) F)) (θ : GL (Fin 2) F ≃* GL (Fin 2) F)
    (h_det : ∀ γ : Γ, ∏ w ∈ S, v w (γ : GL (Fin 2) F).val.det ≤ 1)
    (h_c : ∀ γ : Γ, (γ : GL (Fin 2) F).val 1 0 ≠ 0 →
      1 ≤ ∏ w ∈ S, v w ((γ : GL (Fin 2) F).val 1 0))
    (f : GL (Fin 2) F → ℂ) (x : GL (Fin 2) F)
    (hx_iw : ∀ w ∈ S, x.val = iwasawaMatrix (z w) (x₀ w) (y w) (k w))
    (hθx_iw : ∀ w ∈ S, (θ x).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w))
    (hθ_height : globalHeight S isArch v (fun _ ↦ (θ x).val) =
      globalHeight S isArch v (fun _ ↦ x.val)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf_supp : ∀ g : GL (Fin 2) F, f g ≠ 0 → c₀ ≤ globalHeight S isArch v (fun w ↦ k w * g.val))
    (h_cusp : c₀⁻¹ < globalHeight S isArch v (fun _ ↦ x.val) ^ 2)
    (hf_vanish : ∀ b ∈ blockParabolicSubgroup borelBlockPartitionTwo F,
      ∀ y : GL (Fin 2) F, IsTwistedConjugate θ b y → f y = 0) :
    twistedAutomorphicKernel Γ θ f x x = 0 := by
  rw [gl2_twistedKernel_eq_borel_sum_of_siegel_cusp S isArch v hv0 hv_nonneg hvmul z x₀ y hz hy k hk
    z' x₀' y' hz' hy' k' hk' Γ θ h_det h_c f x hx_iw hθx_iw hθ_height hc₀ hf_supp h_cusp]
  have hzero : ∀ γ : {γ : Γ // (γ : GL (Fin 2) F) ∈
      blockParabolicSubgroup borelBlockPartitionTwo F},
      f (x⁻¹ * ((γ : Γ) : GL (Fin 2) F) * θ x) = 0 := fun γ ↦
    hf_vanish ((γ : Γ) : GL (Fin 2) F) γ.2 _ ((isTwistedConjugate_iff _ _ _).mpr ⟨x, rfl⟩)
  simp_rw [hzero]; exact tsum_zero

end CuspKernel

/-- Any nonsplit toric matrix `toricMatrix τ a b` ($b \neq 0$, $\tau$ nonsquare) lifts to an
invertible element of $\mathrm{GL}_2(F)$ outside $B(F)$. -/
theorem toricMatrix_unit_notMem_borel {F : Type*} [Field F] {τ a b : F}
    (hτ : ¬ IsSquare τ) (hb : b ≠ 0) :
    ∃ g : GL (Fin 2) F, g.val = toricMatrix τ a b ∧
      g ∉ blockParabolicSubgroup borelBlockPartitionTwo F := by
  let g : GL (Fin 2) F := Matrix.nonsingInvUnit (toricMatrix τ a b)
    (isUnit_iff_ne_zero.mpr (toricMatrix_det_ne_zero hτ (Or.inr hb)))
  exact ⟨g, rfl, fun hg ↦ hb (upperTri_inter_toricMatrix
    ((mem_borelBlockPartitionTwo_iff g).mp hg)).1⟩

/-- No $\mathrm{GL}_2(F)$-conjugate of a nonsplit toric element `toricMatrix τ a b` ($b \neq 0$,
$\tau$ nonsquare) lies in $B(F)$. -/
theorem toricMatrix_conj_notMem_borel {F : Type*} [Field F] {τ a b : F}
    (hτ : ¬ IsSquare τ) (hb : b ≠ 0) {g : GL (Fin 2) F} (hg : g.val = toricMatrix τ a b)
    (h : GL (Fin 2) F) :
    h⁻¹ * g * h ∉ blockParabolicSubgroup borelBlockPartitionTwo F := by
  intro hp; let p : GL (Fin 2) F := h⁻¹ * g * h
  have hp10 : p.val 1 0 = 0 := (mem_borelBlockPartitionTwo_iff p).mp hp
  have htrace : p.val.trace = a + a := by
    have hp_val : p.val = ((h⁻¹).val * g.val) * h.val := by dsimp [p]
    rw [hp_val, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, one_mul, hg, Matrix.trace_fin_two,
      toricMatrix_zero_zero, toricMatrix_one_one]
  have hdet : p.val.det = a ^ 2 - τ * b ^ 2 := by
    have hp_val : p.val = (h⁻¹).val * g.val * h.val := by dsimp [p]
    rw [hp_val, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
      Matrix.det_one, one_mul, hg, det_toricMatrix]
  rw [Matrix.trace_fin_two] at htrace; rw [Matrix.det_fin_two, hp10, mul_zero, sub_zero] at hdet
  have hsq : (p.val 0 0 - a) ^ 2 = τ * b ^ 2 := by linear_combination p.val 0 0 * htrace - hdet
  apply hτ; refine ⟨(p.val 0 0 - a) / b, ?_⟩
  rw [div_mul_div_comm, ← sq, ← sq, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]

/-- Concrete elliptic witness over $\mathbb{Q}$ ($\tau = -1$): $\iota_{-1}(1, 1)$ is invertible and
neither it nor any of its $\mathrm{GL}_2(\mathbb{Q})$-conjugates lies in $B(\mathbb{Q})$. -/
theorem exists_elliptic_toricMatrix_notMem_borel_rat :
    ∃ g : GL (Fin 2) ℚ, g.val = toricMatrix (-1 : ℚ) 1 1 ∧
      g ∉ blockParabolicSubgroup borelBlockPartitionTwo ℚ ∧
      ∀ h : GL (Fin 2) ℚ, h⁻¹ * g * h ∉ blockParabolicSubgroup borelBlockPartitionTwo ℚ := by
  have hτ : ¬ IsSquare (-1 : ℚ) := by rintro ⟨x, hx⟩; linarith [mul_self_nonneg x]
  obtain ⟨g, hg, hnot⟩ := toricMatrix_unit_notMem_borel (a := (1 : ℚ)) (b := (1 : ℚ)) hτ one_ne_zero
  exact ⟨g, hg, hnot, toricMatrix_conj_notMem_borel hτ one_ne_zero hg⟩

/-- Joint-satisfiability witness for `gl2_twistedKernel_eq_borel_sum_of_siegel_cusp` and
`gl2_twistedKernel_eq_zero_of_siegel_cusp_of_elliptic` over $\mathrm{GL}_2(\mathbb{Z}) \le
\mathrm{GL}_2(\mathbb{Q})$ at $x = \mathrm{diag}(2, 1)$ with an elliptic toric test function. -/
theorem exists_gl2_siegel_cusp_witness :
    let Γ : Subgroup (GL (Fin 2) ℚ) :=
      Subgroup.map (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)) ⊤
    let θ := MulEquiv.refl (GL (Fin 2) ℚ)
    let x : GL (Fin 2) ℚ := ⟨upperTriGL2 2 0 1, upperTriGL2 (1 / 2) 0 1,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    ∃ g₀ : GL (Fin 2) ℚ, g₀.val = toricMatrix (-1 : ℚ) 1 1 ∧
      (1 : ℝ)⁻¹ < globalHeight ({()} : Finset Unit) (fun _ ↦ true)
        (fun _ (q : ℚ) ↦ |(q : ℝ)|) (fun _ ↦ x.val) ^ 2 ∧
      twistedAutomorphicKernel Γ θ (Set.indicator {g₀} (fun _ ↦ (1 : ℂ))) x x = 0 := by
  extract_lets Γ θ x
  obtain ⟨g₀, hg₀, _, hg₀_conj⟩ := exists_elliptic_toricMatrix_notMem_borel_rat
  let f : GL (Fin 2) ℚ → ℂ := Set.indicator {g₀} (fun _ ↦ (1 : ℂ))
  let v : Unit → ℚ → ℝ := fun _ q ↦ |(q : ℝ)|
  have hk1 : ∀ w ∈ ({()} : Finset Unit), IsArchCompactPreserve (v w) 1 := fun _ _ ↦
    ⟨by norm_num [v], fun g ↦ by simp [bottomRowNormSqArch_def, v]⟩
  have hH_x : globalHeight ({()} : Finset Unit) (fun _ ↦ true) v (fun _ ↦ x.val) = 2 := by
    simp [globalHeight_singleton, localHeight_true, localHeightArch_def, x, v,
      bottomRowNormSqArch_def]
  have h_det : ∀ γ : Γ, ∏ w ∈ ({()} : Finset Unit), v w (γ : GL (Fin 2) ℚ).val.det ≤ 1 := by
    rintro ⟨γ, γ₀, -, rfl⟩
    have hdet_map : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) γ₀).val.det =
        ((γ₀.val.det : ℤ) : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) γ₀.val).symm
    simp only [Finset.prod_singleton, v, hdet_map, ← Matrix.GeneralLinearGroup.val_det_apply]
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det γ₀) with hd | hd <;> simp [hd]
  have h_c : ∀ γ : Γ, (γ : GL (Fin 2) ℚ).val 1 0 ≠ 0 →
      1 ≤ ∏ w ∈ ({()} : Finset Unit), v w ((γ : GL (Fin 2) ℚ).val 1 0) := by
    rintro ⟨γ, γ₀, -, rfl⟩; intro hc_ne
    have h10 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) γ₀).val 1 0 =
        ((γ₀.val 1 0 : ℤ) : ℚ) := rfl
    simp only [Finset.prod_singleton, v] at *
    rw [h10] at hc_ne ⊢
    exact_mod_cast Int.one_le_abs fun h0 ↦ hc_ne (by rw [h0, Int.cast_zero])
  have hf_supp : ∀ g : GL (Fin 2) ℚ, f g ≠ 0 →
      (1 : ℝ) ≤ globalHeight ({()} : Finset Unit) (fun _ ↦ true) v
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℚ) * g.val) := by
    intro g hg
    obtain rfl : g = g₀ := by by_contra hne; exact hg (Set.indicator_of_notMem (by simpa) _)
    simp [globalHeight_singleton, localHeight_true, localHeightArch_def, hg₀, v,
      bottomRowNormSqArch_def]; norm_num
  have hf_vanish : ∀ b ∈ blockParabolicSubgroup borelBlockPartitionTwo ℚ,
      ∀ y : GL (Fin 2) ℚ, IsTwistedConjugate θ b y → f y = 0 := by
    rintro b hb y hy; rw [isTwistedConjugate_iff] at hy; rcases hy with ⟨h, rfl⟩
    rw [show f (h⁻¹ * b * θ h) = Set.indicator {g₀} (fun _ ↦ (1 : ℂ)) (h⁻¹ * b * h) by rfl,
      Set.indicator_of_notMem]
    intro hy; apply hg₀_conj h⁻¹
    rwa [show b = (h⁻¹)⁻¹ * g₀ * h⁻¹ by rw [← Set.mem_singleton_iff.mp hy]; group] at hb
  refine ⟨g₀, hg₀, by rw [hH_x]; norm_num, ?_⟩
  exact gl2_twistedKernel_eq_zero_of_siegel_cusp_of_elliptic ({()} : Finset Unit) (fun _ ↦ true) v
    (fun _ _ ↦ by simp [v]) (fun _ _ _ ↦ abs_nonneg _) (fun _ _ r s ↦ by simp [v, abs_mul])
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ _ ↦ by norm_num [v])
    (fun _ _ ↦ by norm_num [v]) (fun _ ↦ 1) hk1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ _ ↦ by norm_num [v]) (fun _ _ ↦ by norm_num [v]) (fun _ ↦ 1) hk1 Γ θ h_det h_c f x
    (fun _ _ ↦ by simp [x, iwasawaMatrix_def])
    (fun _ _ ↦ by change x.val = _; simp [x, iwasawaMatrix_def]) rfl one_pos hf_supp
    (by rw [hH_x]; norm_num) hf_vanish

end GL2SiegelCuspBorel

end AutomorphicForm
