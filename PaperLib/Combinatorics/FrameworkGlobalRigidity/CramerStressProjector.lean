module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.FacialStressChain

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Undirected Rigidity Matrix and Rational Cramer Stress Projector

This module constructs the undirected polynomial rigidity matrix of a bar-and-joint framework on
$\mathrm{Fin}\,n$ in $\mathbb{R}^d$ together with a rational-polynomial Cramer basis of the
equilibrium stress space $\mathcal{S}(G, q)$ valid near any generic configuration $p$. It also
provides the associated symmetric polynomial stress-matrix pencil used for generic semidefinite
stability descent.

## Main declarations

* `EuclideanGeometry.undirRigMat`: undirected edge-by-coordinate rigidity matrix of $(G, q)$.
* `EuclideanGeometry.undirRigMat_transpose_mulVec`: identity relating $R(G, q)^\top x$ to the
  action of $\Omega(\mathrm{edgeToStress}_G(x))$ on the coordinate columns of $q$.
* `EuclideanGeometry.isEquilibriumStress_edgeToStress_iff`: characterization of equilibrium
  stresses via $\ker R(G, q)^\top$.
* `EuclideanGeometry.exists_cramer_stress_projector`: rational-polynomial Cramer basis and
  projection residual formula for $\mathcal{S}(G, q)$ near a generic configuration $p$.
* `EuclideanGeometry.polyEdgeStressMat`, `EuclideanGeometry.polyEdgeStressMat_transpose`,
  `EuclideanGeometry.sum_polyEdgeStressMat_aeval`: symmetric polynomial stress-matrix pencil
  associated to an edge-basis matrix.
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

private noncomputable def symRigEntry {n : ℕ} (d : ℕ) (e : Sym2 (Fin n))
    (x : Fin n × Fin d) : MvPolynomial (Fin n × Fin d) ℚ :=
  Sym2.lift ⟨fun i j ↦
      (if x.1 = i then MvPolynomial.X (i, x.2) - MvPolynomial.X (j, x.2) else 0) +
      (if x.1 = j then MvPolynomial.X (j, x.2) - MvPolynomial.X (i, x.2) else 0),
    fun _ _ ↦ add_comm _ _⟩ e

/-- Undirected rigidity matrix $R(G, q) \in \mathrm{Mat}_{E(G) \times (n \times d)}(\mathbb{R})$
of a framework $(G, q)$ on $\mathrm{Fin}\,n$ in $\mathbb{R}^d$. -/
noncomputable def undirRigMat {n d : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix G.edgeSet (Fin n × Fin d) ℝ :=
  fun e x ↦ MvPolynomial.aeval (fun y : Fin n × Fin d ↦ q y.1 y.2) (symRigEntry d e.1 x)

private lemma sum_edgeToStress_pair' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (x : G.edgeSet → ℝ) (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i : Fin n, ∑ j : Fin n, edgeToStress G x i j * g i j =
      2 * ∑ e : G.edgeSet, x e * Sym2.lift ⟨g, hg⟩ e.1 := by
  classical
  let f : G.edgeSet → ℝ := fun e ↦ x e * Sym2.lift ⟨g, hg⟩ e.1
  have h1 : ∑ i : Fin n, ∑ j : Fin n, edgeToStress G x i j * g i j =
      ∑ e : G.edgeSet, ∑ ij : Fin n × Fin n,
        if G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = e.1 then f e else 0 := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : G.Adj ij.1 ij.2
    · rw [edgeToStress_of_adj G x h]
      simp only [h, true_and]
      rw [Finset.sum_eq_single ⟨s(ij.1, ij.2), G.mem_edgeSet.mpr h⟩]
      · simp [f]
      · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ (hne (Subtype.ext heq.symm)).elim
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    · rw [edgeToStress_of_not_adj G x h]
      simp [h]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.inductionOn with | _ a b =>
  have hab : G.Adj a b := he
  have hset :
      (Finset.univ.filter fun ij : Fin n × Fin n ↦ G.Adj ij.1 ij.2 ∧ s(ij.1, ij.2) = s(a, b)) =
      {(a, b), (b, a)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
    exact ⟨And.right, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hab, Or.inl ⟨rfl, rfl⟩⟩)
      fun ⟨rfl, rfl⟩ ↦ ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [← Finset.sum_filter, hset, Finset.sum_const,
    Finset.card_pair fun h ↦ hab.ne (Prod.mk.inj h).1, nsmul_eq_mul, Nat.cast_ofNat]

private lemma undirRigMat_mulVec {n d : ℕ} (G : SimpleGraph (Fin n))
    (q u : Fin n → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) :
    (undirRigMat G q *ᵥ (fun x : Fin n × Fin d ↦ u x.1 x.2)) e =
      Sym2.lift ⟨fun i j ↦ ⟪q i - q j, u i - u j⟫_ℝ, fun i j ↦ by
        dsimp only
        rw [show q j - q i = -(q i - q j) by abel, show u j - u i = -(u i - u j) by abel,
          inner_neg_neg]⟩ e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ i j =>
  simp only [Matrix.mulVec, dotProduct, undirRigMat, symRigEntry, Sym2.lift_mk,
    Fintype.sum_prod_type]
  have h1 : ∀ v : Fin n, ∑ s : Fin d,
      MvPolynomial.aeval (R := ℚ) (fun y : Fin n × Fin d ↦ q y.1 y.2)
        ((if v = i then MvPolynomial.X (i, s) - MvPolynomial.X (j, s) else 0) +
         (if v = j then MvPolynomial.X (j, s) - MvPolynomial.X (i, s) else 0)) * u v s =
      (if v = i then ∑ s : Fin d, (q i s - q j s) * u i s else 0) +
      (if v = j then ∑ s : Fin d, (q j s - q i s) * u j s else 0) := fun v ↦ by
    by_cases hvi : v = i
    · subst hvi
      by_cases hij : v = j
      · subst hij; simp
      · simp [hij]
    · by_cases hvj : v = j
      · subst hvj; simp [hvi]
      · simp [hvi, hvj]
  simp_rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- The $(v, s)$-component of $R(G, q)^\top x$ equals the $v$-entry of $\Omega(\omega_x) q^{(s)}$,
where $q^{(s)}_i = q_i(s)$. -/
theorem undirRigMat_transpose_mulVec {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [Fintype G.edgeSet]
    (q : Fin n → EuclideanSpace ℝ (Fin d)) (x : G.edgeSet → ℝ) (v : Fin n) (s : Fin d) :
    ((undirRigMat G q)ᵀ *ᵥ x) (v, s) =
      (stressMatrix (edgeToStress G x) *ᵥ (fun i ↦ q i s)) v := by
  let u : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if i = v then EuclideanSpace.single s (1 : ℝ) else 0
  have hu_coord : (fun y : Fin n × Fin d ↦ u y.1 y.2) = Pi.single (v, s) (1 : ℝ) := by
    ext ⟨i, k⟩
    by_cases hi : i = v <;> by_cases hk : k = s <;>
      simp [u, hi, hk, EuclideanSpace.single, Prod.mk.injEq]
  have h1 : ((undirRigMat G q)ᵀ *ᵥ x) (v, s) =
      x ⬝ᵥ (undirRigMat G q *ᵥ (fun y : Fin n × Fin d ↦ u y.1 y.2)) := by
    rw [hu_coord, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
  have h2 : x ⬝ᵥ (undirRigMat G q *ᵥ (fun y : Fin n × Fin d ↦ u y.1 y.2)) =
      ∑ e : G.edgeSet, x e * Sym2.lift ⟨fun i j ↦ ⟪q i - q j, u i - u j⟫_ℝ, fun i j ↦ by
        dsimp only
        rw [show q j - q i = -(q i - q j) by abel, show u j - u i = -(u i - u j) by abel,
          inner_neg_neg]⟩ e.1 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [undirRigMat_mulVec]
  have hfs := isFrameworkStress_edgeToStress G x
  have h3 := sum_edgeToStress_pair' G x (fun i j ↦ ⟪q i - q j, u i - u j⟫_ℝ) (fun i j ↦ by
    rw [show q j - q i = -(q i - q j) by abel, show u j - u i = -(u i - u j) by abel,
      inner_neg_neg])
  have h4 := hfs.sum_inner_sub_eq_two_mul_sum_inner q u
  have h5 : ∑ i : Fin n, ⟪u i, ∑ j : Fin n, edgeToStress G x i j • (q i - q j)⟫_ℝ =
      (stressMatrix (edgeToStress G x) *ᵥ (fun i ↦ q i s)) v := by
    rw [Finset.sum_eq_single v]
    · simp only [u, ↓reduceIte, EuclideanSpace.inner_single_left, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have hrow := sum_stressMatrix_smul hfs.diag_eq_zero (fun i ↦ q i s) v
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hrow.symm
    · intro i _ hiv; simp [u, hiv]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  linarith

/-- An edge-weight vector $x \colon E(G) \to \mathbb{R}$ induces an equilibrium stress of $(G, q)$
if and only if $R(G, q)^\top x = 0$. -/
theorem isEquilibriumStress_edgeToStress_iff {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [Fintype G.edgeSet]
    (q : Fin n → EuclideanSpace ℝ (Fin d)) (x : G.edgeSet → ℝ) :
    IsEquilibriumStress G q (edgeToStress G x) ↔ (undirRigMat G q)ᵀ *ᵥ x = 0 := by
  have hfs := isFrameworkStress_edgeToStress G x
  rw [hfs.isEquilibriumStress_iff_sum_stressMatrix_smul]
  refine ⟨fun h ↦ funext fun ⟨v, s⟩ ↦ ?_, fun h v ↦ ?_⟩
  · rw [undirRigMat_transpose_mulVec]
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z s) (h v)
    simpa [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Matrix.mulVec, dotProduct] using hv
  · ext s
    have hvs : ((undirRigMat G q)ᵀ *ᵥ x) (v, s) = 0 := congr_fun h (v, s)
    rw [undirRigMat_transpose_mulVec] at hvs
    simpa [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Matrix.mulVec, dotProduct]
      using hvs

private lemma sum_split_emb {β M : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid M]
    {R : ℕ} (cJ : Fin R ↪ β) (f : β → M) :
    ∑ s : β, f s = (∑ j : Fin R, f (cJ j)) +
      ∑ u : ({s : β | s ∉ Finset.univ.image cJ} : Set β), f u.1 := by
  let Jset : Finset β := Finset.univ.image cJ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : β ↦ s ∈ Jset) f]
  congr 1
  · have hflt : Finset.univ.filter (fun s : β ↦ s ∈ Jset) = Jset := by ext s; simp
    rw [hflt]
    exact Finset.sum_image fun _ _ _ _ h ↦ cJ.injective h
  · exact (Finset.sum_bij (fun (u : ({s : β | s ∉ Jset} : Set β)) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm

/-- **Rational Cramer Equilibrium-Stress Projector**: for any generic configuration $p \colon
\mathrm{Fin}\,n \to \mathbb{R}^d$, extracting a maximal nonsingular minor of $R(G, p)^\top$ yields a
non-pivot edge set $\bar{B} \subseteq E(G)$, a polynomial matrix $K_{\mathrm{stress}}(X)$ whose
columns evaluate to equilibrium stresses at **every** configuration $q$, a minor determinant
$D_{\mathrm{poly}}(X)$ nonvanishing at $p$, and an explicit Cramer residual formula projecting any
edge vector $x$ into $\mathcal{S}(G, q)$ whenever $D_{\mathrm{poly}}(q) \ne 0$. -/
theorem exists_cramer_stress_projector {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [Fintype G.edgeSet]
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    ∃ (Bbar : Set G.edgeSet) (_ : Fintype Bbar)
      (K_stress : Matrix G.edgeSet Bbar (MvPolynomial (Fin n × Fin d) ℚ))
      (D_poly : MvPolynomial (Fin n × Fin d) ℚ)
      (N_num : G.edgeSet → (Fin n × Fin d) → MvPolynomial (Fin n × Fin d) ℚ),
      MvPolynomial.aeval (fun y : Fin n × Fin d ↦ p y.1 y.2) D_poly ≠ 0 ∧
      (∀ (q : Fin n → EuclideanSpace ℝ (Fin d)) (c : Bbar → ℝ),
        IsEquilibriumStress G q
          (edgeToStress G ((K_stress.map
            (MvPolynomial.aeval (fun y : Fin n × Fin d ↦ q y.1 y.2))) *ᵥ c))) ∧
      (∀ (q : Fin n → EuclideanSpace ℝ (Fin d)),
        MvPolynomial.aeval (fun y : Fin n × Fin d ↦ q y.1 y.2) D_poly ≠ 0 →
        ∀ x : G.edgeSet → ℝ,
          let q_c : Fin n × Fin d → ℝ := fun y ↦ q y.1 y.2
          let d_q : ℝ := MvPolynomial.aeval q_c D_poly
          let c_x : Bbar → ℝ := d_q⁻¹ • (fun u ↦ x u.1)
          let x_proj : G.edgeSet → ℝ := (K_stress.map (MvPolynomial.aeval q_c)) *ᵥ c_x
          ∀ e : G.edgeSet,
            x_proj e - x e =
              -d_q⁻¹ * ∑ y : Fin n × Fin d,
                MvPolynomial.aeval q_c (N_num e y) * ((undirRigMat G q)ᵀ *ᵥ x) y) := by
  classical
  let σ := Fin n × Fin d
  let p_c : σ → ℝ := fun y ↦ p y.1 y.2
  have hp_indep : AlgebraicIndependent ℚ p_c := hp
  let T_poly : Matrix σ G.edgeSet (MvPolynomial σ ℚ) := fun y e ↦ symRigEntry d e.1 y
  let T₀ : Matrix σ G.edgeSet ℝ := T_poly.map (MvPolynomial.aeval p_c)
  let R : ℕ := T₀.rank
  obtain ⟨rB, cJ, hdet_p⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := T₀) (p := R)).mp le_rfl
  let Jset : Finset G.edgeSet := Finset.univ.image cJ
  let Bbar : Set G.edgeSet := {e : G.edgeSet | e ∉ Jset}
  let invJ : ∀ e : G.edgeSet, e ∈ Jset → Fin R := fun e he ↦
    Classical.choose (Finset.mem_image.mp he)
  have hcJ_invJ : ∀ (e : G.edgeSet) (he : e ∈ Jset), cJ (invJ e he) = e := fun e he ↦
    (Classical.choose_spec (Finset.mem_image.mp he)).2
  have hinvJ_cJ : ∀ (j : Fin R) (hj : cJ j ∈ Jset), invJ (cJ j) hj = j := fun j hj ↦
    cJ.injective (hcJ_invJ (cJ j) hj)
  let A_poly : Matrix (Fin R) (Fin R) (MvPolynomial σ ℚ) := T_poly.submatrix rB cJ
  let B_poly : Matrix (Fin R) Bbar (MvPolynomial σ ℚ) := fun i u ↦ T_poly (rB i) u.1
  let D_poly : MvPolynomial σ ℚ := A_poly.det
  let K_stress : Matrix G.edgeSet Bbar (MvPolynomial σ ℚ) := fun e u ↦
    if he : e ∈ Jset then -((A_poly.adjugate * B_poly) (invJ e he) u)
    else if (⟨e, he⟩ : Bbar) = u then D_poly else 0
  let N_num : G.edgeSet → σ → MvPolynomial σ ℚ := fun e y ↦
    if he : e ∈ Jset then
      ∑ i : Fin R, if rB i = y then A_poly.adjugate (invJ e he) i else 0
    else 0
  have hDp_ne : MvPolynomial.aeval p_c D_poly ≠ 0 := by
    have hmap := RingHom.map_det (MvPolynomial.aeval (R := ℚ) p_c).toRingHom A_poly
    exact fun h0 ↦ hdet_p (hmap.symm.trans h0)
  have hK_on_J : ∀ (j : Fin R) (u : Bbar),
       K_stress (cJ j) u = -((A_poly.adjugate * B_poly) j u) := fun j u ↦ by
    have hj : cJ j ∈ Jset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simp [K_stress, hj, hinvJ_cJ j hj]
  have hK_off_J : ∀ (v u : Bbar),
      K_stress v.1 u = if v = u then D_poly else 0 := fun ⟨e, he⟩ u ↦ by
    have he' : e ∉ Jset := he
    simp [K_stress, he']
  have hTK_rB : ∀ (i : Fin R) (u : Bbar), (T_poly * K_stress) (rB i) u = 0 := fun i u ↦ by
    rw [Matrix.mul_apply, sum_split_emb cJ]
    have hs1 : ∑ j : Fin R, T_poly (rB i) (cJ j) * K_stress (cJ j) u =
        -((A_poly * (A_poly.adjugate * B_poly)) i u) := by
      simp_rw [hK_on_J, mul_neg, Finset.sum_neg_distrib]
      rfl
    have hs2 : ∑ v : Bbar, T_poly (rB i) v.1 * K_stress v.1 u = D_poly * B_poly i u := by
      simp_rw [hK_off_J]
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, B_poly]
        exact mul_comm _ _
      · intro v _ hvu; simp [hvu]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    rw [hs1, hs2, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul]
    exact neg_add_cancel (D_poly * B_poly i u)
  have hTK_zero : T_poly * K_stress = 0 := by
    refine Matrix.ext fun y u ↦ ?_
    rw [Matrix.zero_apply]
    refine algebraicIndependent_iff.mp hp_indep _ ?_
    let A₀ : Matrix (Fin R) (Fin R) ℝ := T₀.submatrix rB cJ
    let C_sub : Matrix G.edgeSet (Fin R) ℝ := (T₀ᵀ).submatrix id rB
    have hker_sub : LinearMap.ker C_sub.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv_cJ : A₀ᵀ *ᵥ v = 0 := funext fun j ↦ congr_fun hv (cJ j)
      have hadj := congrArg (fun z ↦ (A₀ᵀ).adjugate *ᵥ z) hv_cJ
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
      ext i
      exact (mul_eq_zero.mp (congr_fun hadj i)).resolve_left hdet_p
    have hfin_sub : Module.finrank ℝ (LinearMap.range C_sub.mulVecLin) = R := by
      have hrn := LinearMap.finrank_range_add_finrank_ker C_sub.mulVecLin
      rw [hker_sub, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hrn
      exact hrn
    have hle_range : LinearMap.range C_sub.mulVecLin ≤ LinearMap.range (T₀ᵀ).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun row ↦ ∑ i : Fin R, if row = rB i then v i else 0, ?_⟩
      ext e
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C_sub, Matrix.submatrix_apply,
        id_eq]
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (rB i)]
      · simp
      · intro row _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hfin_T₀T : Module.finrank ℝ (LinearMap.range (T₀ᵀ).mulVecLin) = R := by
      change (T₀ᵀ).rank = R
      rw [Matrix.rank_transpose]
    have heq_range : LinearMap.range C_sub.mulVecLin = LinearMap.range (T₀ᵀ).mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hle_range (by omega)
    obtain ⟨α_vec, hα_vec⟩ : (T₀ᵀ).mulVecLin (Pi.single y (1 : ℝ)) ∈
        LinearMap.range C_sub.mulVecLin := by
      rw [heq_range]
      exact ⟨Pi.single y (1 : ℝ), rfl⟩
    have hrow_eq : ∀ e : G.edgeSet, T₀ y e = ∑ i : Fin R, α_vec i * T₀ (rB i) e := fun e ↦ by
      have he := (congr_fun hα_vec e).symm
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C_sub, Matrix.submatrix_apply,
        Matrix.transpose_apply, id_eq, Pi.single_apply] at he
      rw [Finset.sum_eq_single y (fun z _ hne ↦ by simp [hne])
        (fun hm ↦ (hm (Finset.mem_univ y)).elim)] at he
      simp only [↓reduceIte, mul_one] at he
      rw [he]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    let φ_p : MvPolynomial σ ℚ →+* ℝ := (MvPolynomial.aeval (R := ℚ) p_c).toRingHom
    change φ_p ((T_poly * K_stress) y u) = 0
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_mul]
    change ∑ e : G.edgeSet, T₀ y e * φ_p (K_stress e u) = 0
    simp_rw [hrow_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hzero_i : ∑ e : G.edgeSet, T₀ (rB i) e * φ_p (K_stress e u) = 0 := by
      have h := congrArg φ_p (hTK_rB i u)
      simpa [Matrix.mul_apply, map_sum, map_mul, T₀, φ_p] using h
    rw [hzero_i, mul_zero]
  refine ⟨Bbar, inferInstance, K_stress, D_poly, N_num, hDp_ne, ?_, ?_⟩
  · intro q c
    rw [isEquilibriumStress_edgeToStress_iff]
    let q_c : σ → ℝ := fun y ↦ q y.1 y.2
    have hT_eq : (undirRigMat G q)ᵀ = T_poly.map (MvPolynomial.aeval q_c) := rfl
    rw [hT_eq, Matrix.mulVec_mulVec]
    have hmul :
        (T_poly.map (MvPolynomial.aeval q_c)) * (K_stress.map (MvPolynomial.aeval q_c)) = 0 := by
      refine Matrix.ext fun y u ↦ ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have h0 := congrArg (MvPolynomial.aeval q_c) (congr_fun (congr_fun hTK_zero y) u)
      simpa [Matrix.mul_apply, map_sum, map_mul] using h0
    rw [hmul, Matrix.zero_mulVec]
  · intro q hdq_ne x q_c d_q c_x x_proj e
    let φ_q : MvPolynomial σ ℚ →+* ℝ := (MvPolynomial.aeval (R := ℚ) q_c).toRingHom
    let A_q : Matrix (Fin R) (Fin R) ℝ := ((undirRigMat G q)ᵀ).submatrix rB cJ
    let B_q : Matrix (Fin R) Bbar ℝ := fun i u ↦ (undirRigMat G q)ᵀ (rB i) u.1
    have hAq_det : d_q = A_q.det := RingHom.map_det φ_q A_poly
    have hadj_q : (A_poly.adjugate).map φ_q = A_q.adjugate := by
      change φ_q.mapMatrix A_poly.adjugate = A_q.adjugate
      rw [RingHom.map_adjugate]
      rfl
    by_cases he : e ∈ Jset
    · let j : Fin R := invJ e he
      have hcj : cJ j = e := hcJ_invJ e he
      have hproj_j : x_proj (cJ j) = -d_q⁻¹ * ((A_q.adjugate *ᵥ (B_q *ᵥ fun u ↦ x u.1)) j) := by
        change ∑ u : Bbar, φ_q (K_stress (cJ j) u) * (d_q⁻¹ * x u.1) = _
        simp_rw [hK_on_J, map_neg]
        have hentry : ∀ u : Bbar, φ_q ((A_poly.adjugate * B_poly) j u) =
            (A_q.adjugate * B_q) j u := fun u ↦ by
          rw [Matrix.mul_apply, map_sum]
          simp_rw [map_mul]
          rw [Matrix.mul_apply, ← hadj_q]
          rfl
        simp_rw [hentry]
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, neg_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrhs_rB : ∀ i : Fin R,
          ((undirRigMat G q)ᵀ *ᵥ x) (rB i) =
            (A_q *ᵥ fun k ↦ x (cJ k)) i + (B_q *ᵥ fun u ↦ x u.1) i := fun i ↦ by
        change ∑ e' : G.edgeSet, (undirRigMat G q)ᵀ (rB i) e' * x e' = _
        rw [sum_split_emb cJ]
        rfl
      have hadj_x : (A_q.adjugate *ᵥ (A_q *ᵥ fun k ↦ x (cJ k))) j = d_q * x (cJ j) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← hAq_det, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      have hN_sum : ∑ y : σ, φ_q (N_num (cJ j) y) * ((undirRigMat G q)ᵀ *ᵥ x) y =
          (A_q.adjugate *ᵥ fun i ↦ ((undirRigMat G q)ᵀ *ᵥ x) (rB i)) j := by
        have hj_mem : cJ j ∈ Jset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        simp only [N_num, hj_mem, ↓reduceDIte, hinvJ_cJ j hj_mem, map_sum]
        have hite : ∀ (y : σ) (i : Fin R),
            φ_q (if rB i = y then A_poly.adjugate j i else 0) =
              if rB i = y then A_q.adjugate j i else 0 := fun y i ↦ by
          by_cases hiy : rB i = y
          · simp only [hiy, ↓reduceIte]
            exact congr_fun (congr_fun hadj_q j) i
          · simp [hiy]
        simp_rw [hite, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (rB i)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [← hcj, hproj_j]
      change -d_q⁻¹ * (A_q.adjugate *ᵥ (B_q *ᵥ fun u ↦ x u.1)) j - x (cJ j) =
        -d_q⁻¹ * ∑ y : σ, φ_q (N_num (cJ j) y) * ((undirRigMat G q)ᵀ *ᵥ x) y
      rw [hN_sum]
      have hsplit_adj : (A_q.adjugate *ᵥ fun i ↦ ((undirRigMat G q)ᵀ *ᵥ x) (rB i)) j =
          d_q * x (cJ j) + (A_q.adjugate *ᵥ (B_q *ᵥ fun u ↦ x u.1)) j := by
        have hfn : (fun i ↦ ((undirRigMat G q)ᵀ *ᵥ x) (rB i)) =
            (A_q *ᵥ fun k ↦ x (cJ k)) + (B_q *ᵥ fun u ↦ x u.1) := funext hrhs_rB
        rw [hfn, Matrix.mulVec_add, Pi.add_apply, hadj_x]
      rw [hsplit_adj]
      have hdq_inv : d_q⁻¹ * d_q = 1 := inv_mul_cancel₀ hdq_ne
      linear_combination x (cJ j) * hdq_inv
    · have hproj_off : x_proj e = x e := by
        change ∑ u : Bbar, φ_q (K_stress e u) * (d_q⁻¹ * x u.1) = x e
        have hK_e : ∀ u : Bbar, K_stress e u = if (⟨e, he⟩ : Bbar) = u then D_poly else 0 :=
          hK_off_J ⟨e, he⟩
        simp_rw [hK_e]
        rw [Finset.sum_eq_single (⟨e, he⟩ : Bbar)]
        · simp only [↓reduceIte]
          change d_q * (d_q⁻¹ * x e) = x e
          rw [← mul_assoc, mul_inv_cancel₀ hdq_ne, one_mul]
        · intro u _ hne; simp [hne.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp [hproj_off, N_num, he]

/-- Symmetric $n \times n$ polynomial stress matrix induced by column $b$ of an edge-basis matrix
$K \in \mathrm{Mat}_{E(G) \times \iota}(\mathbb{Q}[X_\sigma])$. -/
noncomputable def polyEdgeStressMat {n : ℕ} {σ ι : Type*} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (K : Matrix G.edgeSet ι (MvPolynomial σ ℚ)) (b : ι) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ) :=
  fun i j ↦
    if i = j then
      ∑ k ∈ Finset.univ.erase i,
        if h : G.Adj i k then K ⟨s(i, k), G.mem_edgeSet.mpr h⟩ b else 0
    else
      if h : G.Adj i j then -(K ⟨s(i, j), G.mem_edgeSet.mpr h⟩ b) else 0

/-- Every polynomial stress-pencil basis matrix `polyEdgeStressMat G K b` is symmetric. -/
theorem polyEdgeStressMat_transpose {n : ℕ} {σ ι : Type*} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (K : Matrix G.edgeSet ι (MvPolynomial σ ℚ)) (b : ι) :
    (polyEdgeStressMat G K b)ᵀ = polyEdgeStressMat G K b := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [polyEdgeStressMat, hij, hji, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      simp only [hadj, hadj', ↓reduceDIte, neg_inj]
      exact congrArg (fun e ↦ K e b) (Subtype.ext Sym2.eq_swap)
    · have hnot' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hnot']

/-- Evaluating a real linear combination of `polyEdgeStressMat G K b` at $q_c$ produces the stress
matrix of `edgeToStress G ((K.map (aeval q_c)) *ᵥ c)`. -/
theorem sum_polyEdgeStressMat_aeval {n : ℕ} {σ ι : Type*} [Fintype ι]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K : Matrix G.edgeSet ι (MvPolynomial σ ℚ)) (q_c : σ → ℝ) (c : ι → ℝ) :
    ∑ b : ι, c b • (polyEdgeStressMat G K b).map (MvPolynomial.aeval q_c) =
      stressMatrix (edgeToStress G ((K.map (MvPolynomial.aeval q_c)) *ᵥ c)) := by
  ext i j
  let x_c : G.edgeSet → ℝ := (K.map (MvPolynomial.aeval q_c)) *ᵥ c
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  change (∑ b : ι, c b * MvPolynomial.aeval q_c (polyEdgeStressMat G K b i j)) =
    stressMatrix (edgeToStress G x_c) i j
  by_cases hij : i = j
  · subst hij
    rw [stressMatrix_apply_diag]
    simp only [polyEdgeStressMat, ↓reduceIte, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : G.Adj i k
    · rw [edgeToStress_of_adj G x_c hadj]
      simp only [hadj, ↓reduceDIte, x_c, Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [edgeToStress_of_not_adj G x_c hadj]
      simp [hadj]
  · rw [stressMatrix_apply_of_ne _ hij]
    simp only [polyEdgeStressMat, hij, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · rw [edgeToStress_of_adj G x_c hadj]
      simp only [hadj, ↓reduceDIte, map_neg, mul_neg, Finset.sum_neg_distrib,
        neg_inj, x_c, Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [edgeToStress_of_not_adj G x_c hadj]
      simp [hadj]

end EuclideanGeometry
