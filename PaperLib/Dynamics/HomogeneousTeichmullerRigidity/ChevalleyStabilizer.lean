module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjectiveMeasure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Group.Units

/-!
# Chevalley's Projective Stabilizer Representation

Constructs a finite-dimensional continuous linear representation realizing any proper real
algebraic subgroup `H ≤ GL (Fin N) ℝ` as the projective stabilizer of a point in `ProjSpace M`:

1. Truncate the vanishing ideal `J = I(H) ⊆ ℝ[GL_N]` to degree `d = max deg(generators)`,
   obtaining a finite-dimensional `GL (Fin N) ℝ`-stable subspace `V` of polynomial functions
   under right translation, containing `W = V ∩ J` whose stabilizer in `GL (Fin N) ℝ` is `H`.
2. Pass to `⋀[ℝ]^k V` (`k = dim W ≥ 1`) and the line `p₀ = [v₀]` spanned by
   the wedge product of a basis of `W`, proving via minors and Cramer's rule that `g` stabilizes
   `p₀` in `ProjSpace M` if and only if `g` stabilizes `W` (hence if and only if `g ∈ H`).

## Main declarations

- `Dynamics.glCoordAux`: affine coordinate map `(g_{ij}, det(g⁻¹))` on `GL (Fin N) K`.
- `Dynamics.exists_chevalley_projStabilizer`: Chevalley's projective stabilizer theorem for proper
  real algebraic subgroups of `GL (Fin N) ℝ`.
-/

public section

open Filter Module Set Topology
open scoped Matrix

namespace Dynamics

/-- Affine coordinate evaluation `(g_{i,j}, det(g⁻¹))` on `GL (Fin N) K`. -/
def glCoordAux {N : ℕ} {K : Type*} [CommRing K] (g : GL (Fin N) K) : Fin N × Fin N ⊕ Unit → K
  | Sum.inl p => (g : Matrix (Fin N) (Fin N) K) p.1 p.2
  | Sum.inr () => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det

theorem glCoordAux_def {N : ℕ} {K : Type*} [CommRing K] (g : GL (Fin N) K)
    (k : Fin N × Fin N ⊕ Unit) : glCoordAux g k = match k with
      | Sum.inl p => (g : Matrix (Fin N) (Fin N) K) p.1 p.2
      | Sum.inr () => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det := by
  cases k <;> rfl

/-- Right-translation algebra endomorphism on `MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ`
induced by `x ↦ x * g`. -/
private noncomputable def rightMulPoly {N : ℕ} (g : GL (Fin N) ℝ) :
    MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ →ₐ[ℝ]
      MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ :=
  MvPolynomial.aeval fun k ↦ match k with
    | Sum.inl (i, j) => ∑ m : Fin N, MvPolynomial.C (g.1 m j) * MvPolynomial.X (Sum.inl (i, m))
    | Sum.inr () => MvPolynomial.C (g⁻¹.1.det) * MvPolynomial.X (Sum.inr ())

private theorem eval_rightMulPoly {N : ℕ} (g x : GL (Fin N) ℝ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ) :
    MvPolynomial.eval (glCoordAux x) (rightMulPoly g P) =
      MvPolynomial.eval (glCoordAux (x * g)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [rightMulPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp]; congr 1
    cases k with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      simp only [rightMulPoly, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, glCoordAux, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    | inr u =>
      cases u
      simp only [rightMulPoly, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, glCoordAux, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.det_mul]

private theorem totalDegree_C_mul_le_aux {σ : Type*} (a : ℝ) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.C a * P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.C_mul']
  exact MvPolynomial.totalDegree_smul_le a P

private theorem totalDegree_rightMulPoly_le {N : ℕ} (g : GL (Fin N) ℝ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ) :
    (rightMulPoly g P).totalDegree ≤ P.totalDegree := by
  have hX (k : Fin N × Fin N ⊕ Unit) :
      (rightMulPoly g (MvPolynomial.X k)).totalDegree ≤ 1 := by
    cases k with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      simp only [rightMulPoly, MvPolynomial.aeval_X]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      exact (totalDegree_C_mul_le_aux _ _).trans (MvPolynomial.totalDegree_X _).le
    | inr u =>
      cases u
      simp only [rightMulPoly, MvPolynomial.aeval_X]
      exact (totalDegree_C_mul_le_aux _ _).trans (MvPolynomial.totalDegree_X _).le
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  have h1 : (rightMulPoly g (MvPolynomial.C (P.coeff s)) *
      s.prod fun k e ↦ rightMulPoly g (MvPolynomial.X k ^ e)).totalDegree ≤
      (s.prod fun k e ↦ rightMulPoly g (MvPolynomial.X k ^ e)).totalDegree := by
    simp only [rightMulPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact totalDegree_C_mul_le_aux _ _
  refine h1.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ k ∈ s.support, (rightMulPoly g (MvPolynomial.X k ^ s k)).totalDegree
      ≤ ∑ k ∈ s.support, s k * (rightMulPoly g (MvPolynomial.X k)).totalDegree :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [map_pow]; exact MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ k ∈ s.support, s k := Finset.sum_le_sum fun k _ ↦ by
        simpa using Nat.mul_le_mul_left (s k) (hX k)
    _ ≤ P.totalDegree := Finset.le_sup (f := fun t : _ →₀ ℕ ↦ t.sum fun _ e ↦ e) hs

private theorem continuous_coeff_rightMulPoly {N : ℕ}
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ) (s : (Fin N × Fin N ⊕ Unit) →₀ ℕ) :
    Continuous fun g : GL (Fin N) ℝ ↦ (rightMulPoly g P).coeff s := by
  have hval : Continuous (fun u : GL (Fin N) ℝ ↦ (u : Matrix (Fin N) (Fin N) ℝ)) :=
    Units.continuous_val
  induction P using MvPolynomial.induction_on generalizing s with
  | C a =>
    simp only [rightMulPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact continuous_const
  | add p q hp hq =>
    have hfun : (fun g : GL (Fin N) ℝ ↦ (rightMulPoly g (p + q)).coeff s) =
        fun g ↦ (rightMulPoly g p).coeff s + (rightMulPoly g q).coeff s :=
      funext fun g ↦ by rw [map_add, AddMonoidAlgebra.coeff_add]; rfl
    rw [hfun]
    exact (hp s).add (hq s)
  | mul_X p k hp =>
    have hfun : (fun g : GL (Fin N) ℝ ↦ (rightMulPoly g (p * MvPolynomial.X k)).coeff s) =
        fun g ↦ ∑ x ∈ Finset.antidiagonal s,
          (rightMulPoly g p).coeff x.1 * (rightMulPoly g (MvPolynomial.X k)).coeff x.2 :=
      funext fun g ↦ by rw [map_mul, MvPolynomial.coeff_mul]
    rw [hfun]
    refine continuous_finsetSum _ fun x _ ↦ (hp x.1).mul ?_
    cases k with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      have hXfun : (fun g : GL (Fin N) ℝ ↦
          (rightMulPoly g (MvPolynomial.X (Sum.inl (i, j)))).coeff x.2) =
          fun g ↦ ∑ m : Fin N, g.1 m j * (MvPolynomial.X (Sum.inl (i, m)) :
            MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ).coeff x.2 := by
        ext g
        simp only [rightMulPoly, MvPolynomial.aeval_X, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul]
      rw [hXfun]
      refine continuous_finsetSum _ fun m _ ↦ ?_
      exact ((continuous_apply_apply m j).comp hval).mul continuous_const
    | inr u =>
      cases u
      have hXfun : (fun g : GL (Fin N) ℝ ↦
          (rightMulPoly g (MvPolynomial.X (Sum.inr ()))).coeff x.2) =
          fun g ↦ g⁻¹.1.det * (MvPolynomial.X (Sum.inr ()) :
            MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ).coeff x.2 := by
        ext g
        simp only [rightMulPoly, MvPolynomial.aeval_X, MvPolynomial.coeff_C_mul]
      rw [hXfun]
      exact (Continuous.matrix_det (hval.comp continuous_inv)).mul continuous_const

/-- **Chevalley's Theorem for real algebraic subgroups of `GL (Fin N) ℝ`.** Any proper subgroup
`H ≤ GL (Fin N) ℝ` cut out by real polynomials in `(g_{ij}, det(g⁻¹))` is the stabilizer of a
point `p₀ ∈ ProjSpace M` under a continuous `ρ : GL (Fin N) ℝ →ₜ* GL (Fin M) ℝ`. -/
theorem exists_chevalley_projStabilizer {N : ℕ} (H : Subgroup (GL (Fin N) ℝ))
    (hH : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ),
      ∀ g : GL (Fin N) ℝ, g ∈ H ↔ ∀ P ∈ ℱ, MvPolynomial.eval (glCoordAux g) P = 0)
    (hH_ne : H ≠ ⊤) :
    ∃ (M : ℕ) (ρ : GL (Fin N) ℝ →ₜ* GL (Fin M) ℝ) (p₀ : ProjSpace M),
      ∀ g : GL (Fin N) ℝ, glProjAct (ρ g) p₀ = p₀ ↔ g ∈ H := by
  classical
  obtain ⟨ℱ, hℱ⟩ := hH
  let σ := Fin N × Fin N ⊕ Unit
  let evalGL : MvPolynomial σ ℝ →ₗ[ℝ] (GL (Fin N) ℝ → ℝ) :=
    { toFun := fun P g ↦ MvPolynomial.eval (glCoordAux g) P
      map_add' := fun P Q ↦ funext fun g ↦ map_add (MvPolynomial.eval (glCoordAux g)) P Q
      map_smul' := fun r P ↦ funext fun g ↦ by simp }
  let J : Ideal (MvPolynomial σ ℝ) :=
    { carrier := {P | ∀ h ∈ H, MvPolynomial.eval (glCoordAux h) P = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hp hq h hh ↦ by simp [hp h hh, hq h hh]
      smul_mem' := fun c P hP h hh ↦ by simp [hP h hh] }
  have hℱ_le_J : ℱ ⊆ (J : Set (MvPolynomial σ ℝ)) := fun P hP h hh ↦ (hℱ h).mp hh P hP
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian J
  let d : ℕ := S.sup MvPolynomial.totalDegree
  let PolyD : Submodule ℝ (MvPolynomial σ ℝ) := MvPolynomial.restrictTotalDegree σ ℝ d
  let V : Submodule ℝ (GL (Fin N) ℝ → ℝ) := PolyD.map evalGL
  have _ : Module.Finite ℝ PolyD := inferInstance
  have _ : Module.Finite ℝ V := Module.Finite.map PolyD evalGL
  have hV_inv (g : GL (Fin N) ℝ) {f : GL (Fin N) ℝ → ℝ} (hf : f ∈ V) :
      (fun x ↦ f (x * g)) ∈ V := by
    obtain ⟨P, hP, rfl⟩ := hf
    refine ⟨rightMulPoly g P, ?_, funext fun x ↦ eval_rightMulPoly g x P⟩
    have hPdeg : P.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ P).mp hP
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_rightMulPoly_le g P).trans hPdeg)
  let actV (g : GL (Fin N) ℝ) : V →ₗ[ℝ] V :=
    { toFun := fun f ↦ ⟨fun x ↦ f.1 (x * g), hV_inv g f.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hactV_one : actV 1 = LinearMap.id := by
    ext f x; simp [actV]
  have hactV_mul (g₁ g₂ : GL (Fin N) ℝ) :
      actV (g₁ * g₂) = (actV g₁).comp (actV g₂) := by
    ext f x; simp [actV, mul_assoc]
  let W : Submodule ℝ V :=
    { carrier := {f : V | ∀ h ∈ H, f.1 h = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f₁ f₂} hf₁ hf₂ h hh ↦ by
        change f₁.1 h + f₂.1 h = 0; rw [hf₁ h hh, hf₂ h hh, add_zero]
      smul_mem' := fun r {f} hf h hh ↦ by
        change r * f.1 h = 0; rw [hf h hh, mul_zero] }
  have hW_stab (g : GL (Fin N) ℝ) : W.map (actV g) = W ↔ g ∈ H := by
    constructor
    · intro hmap
      rw [hℱ]
      intro P hP
      have hPJ : P ∈ Ideal.span (S : Set (MvPolynomial σ ℝ)) := by
        rw [Ideal.span, hS]; exact hℱ_le_J hP
      have hS_van (Q : MvPolynomial σ ℝ) (hQ : Q ∈ S) :
          MvPolynomial.eval (glCoordAux g) Q = 0 := by
        have hQd : Q ∈ PolyD := (MvPolynomial.mem_restrictTotalDegree _ _ Q).mpr
          (Finset.le_sup (f := MvPolynomial.totalDegree) hQ)
        have hQJ : Q ∈ J := by rw [← hS]; exact Ideal.subset_span hQ
        let fQ : V := ⟨evalGL Q, ⟨Q, hQd, rfl⟩⟩
        have hfQW : fQ ∈ W := fun h hh ↦ hQJ h hh
        have hgfQ : actV g fQ ∈ W := hmap ▸ ⟨fQ, hfQW, rfl⟩
        have h1 := hgfQ 1 H.one_mem
        simpa [actV, fQ, evalGL] using h1
      have hker : Ideal.span (S : Set (MvPolynomial σ ℝ)) ≤
          RingHom.ker (MvPolynomial.eval (glCoordAux g)) :=
        Ideal.span_le.mpr fun Q hQ ↦ hS_van Q hQ
      exact hker hPJ
    · intro hg
      apply le_antisymm
      · rintro _ ⟨f, hf, rfl⟩ h hh; exact hf (h * g) (H.mul_mem hh hg)
      · intro f hf
        refine ⟨actV g⁻¹ f, fun h hh ↦ hf (h * g⁻¹) (H.mul_mem hh (H.inv_mem hg)), ?_⟩
        rw [← LinearMap.comp_apply, ← hactV_mul, mul_inv_cancel, hactV_one, LinearMap.id_apply]
  have hW_ne : W ≠ ⊥ := by
    intro hbot; apply hH_ne
    rw [eq_top_iff]; intro g _
    exact (hW_stab g).mp (by rw [hbot, Submodule.map_bot])
  let k : ℕ := Module.finrank ℝ W
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let m : ℕ := Module.finrank ℝ W'
  let bW : Module.Basis (Fin k) ℝ W := Module.finBasis ℝ W
  let bW' : Module.Basis (Fin m) ℝ W' := Module.finBasis ℝ W'
  let eWW' : (W × W') ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl W W' hWW'
  let bV : Module.Basis (Fin k ⊕ Fin m) ℝ V := (bW.prod bW').map eWW'
  have hbV_inl (i : Fin k) : bV (Sum.inl i) = (bW i : V) := by
    simp only [bV, Module.Basis.map_apply, Module.Basis.prod_apply]
    change (bW i : V) + 0 = (bW i : V); exact add_zero _
  have hbV_inr (r : Fin m) : bV (Sum.inr r) = (bW' r : V) := by
    simp only [bV, Module.Basis.map_apply, Module.Basis.prod_apply]
    change 0 + (bW' r : V) = (bW' r : V); exact zero_add _
  have hmem_W_iff (v : V) : v ∈ W ↔ ∀ r : Fin m, bV.repr v (Sum.inr r) = 0 := by
    constructor
    · intro hv r
      have hsymm : eWW'.symm v = (⟨v, hv⟩, 0) :=
        eWW'.injective (by
          rw [eWW'.apply_symm_apply]
          change v = v + 0
          exact (add_zero v).symm)
      rw [show bV.repr v = (bW.prod bW').repr (eWW'.symm v) from rfl, hsymm]
      simp
    · intro hr
      rw [← bV.sum_repr v, Fintype.sum_sum_type]
      have h0 : ∑ r : Fin m, bV.repr v (Sum.inr r) • bV (Sum.inr r) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hr r, zero_smul]
      rw [h0, add_zero]
      exact W.sum_mem fun i _ ↦ W.smul_mem _ (hbV_inl i ▸ (bW i).2)
  have hactV_cont (v : V) (idx : Fin k ⊕ Fin m) :
      Continuous fun g : GL (Fin N) ℝ ↦ bV.repr (actV g v) idx := by
    obtain ⟨P, hP, hvP⟩ := v.2
    let suppD : Finset (σ →₀ ℕ) :=
      (Finset.univ.image fun f : σ → Fin (d + 1) ↦
        Finsupp.equivFunOnFinite.symm fun a ↦ (f a).1).filter
        fun s ↦ s.sum (fun _ e ↦ e) ≤ d
    have hmem_suppD (g : GL (Fin N) ℝ) : (rightMulPoly g P).support ⊆ suppD := by
      intro s hs
      have hPdeg : P.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ P).mp hP
      have hdeg : s.sum (fun _ e ↦ e) ≤ d :=
        (Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) hs).trans
          ((totalDegree_rightMulPoly_le g P).trans hPdeg)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨fun a ↦ ⟨s a, Nat.lt_succ_of_le <| by
          by_cases ha : a ∈ s.support
          · exact (Finset.single_le_sum (f := fun b ↦ s b)
              (fun _ _ ↦ Nat.zero_le _) ha).trans hdeg
          · simp [Finsupp.notMem_support_iff.mp ha]⟩, Finset.mem_univ _, by
        ext a; simp⟩, hdeg⟩
    let monoV (s : {s : σ →₀ ℕ // s ∈ suppD}) : V :=
      ⟨evalGL (MvPolynomial.monomial s.1 1),
        ⟨MvPolynomial.monomial s.1 1,
          (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <|
            (MvPolynomial.totalDegree_monomial_le s.1 (1 : ℝ)).trans (Finset.mem_filter.mp s.2).2,
          rfl⟩⟩
    have hdecomp (g : GL (Fin N) ℝ) :
        actV g v = ∑ s ∈ suppD.attach, (rightMulPoly g P).coeff s.1 • monoV s := by
      apply Subtype.ext
      ext x
      have hact_x : (actV g v).1 x = MvPolynomial.eval (glCoordAux x) (rightMulPoly g P) := by
        change v.1 (x * g) = _
        rw [← hvP]
        exact (eval_rightMulPoly g x P).symm
      have hpoly_sum : rightMulPoly g P =
          ∑ s ∈ suppD.attach, (rightMulPoly g P).coeff s.1 •
            MvPolynomial.monomial s.1 (1 : ℝ) := by
        conv_lhs => rw [(rightMulPoly g P).as_sum]
        rw [Finset.sum_subset (hmem_suppD g) (fun s _ hs ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.monomial_zero]),
          ← Finset.sum_attach suppD]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hact_x, hpoly_sum]
      simp [monoV, evalGL, map_sum, Finset.sum_apply]
    have hrepr_eq (g : GL (Fin N) ℝ) :
        bV.repr (actV g v) idx =
          ∑ s ∈ suppD.attach, (rightMulPoly g P).coeff s.1 * bV.repr (monoV s) idx := by
      change bV.coord idx (actV g v) = _
      rw [hdecomp g, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, smul_eq_mul]; rfl
    rw [show (fun g : GL (Fin N) ℝ ↦ bV.repr (actV g v) idx) =
      fun g ↦ ∑ s ∈ suppD.attach, (rightMulPoly g P).coeff s.1 * bV.repr (monoV s) idx
      from funext hrepr_eq]
    exact continuous_finsetSum _ fun s _ ↦
      (continuous_coeff_rightMulPoly P s.1).mul continuous_const
  let bV' : Module.Basis (Fin (k + m)) ℝ V := bV.reindex finSumFinEquiv
  have hbV'_cast (i : Fin k) : bV' (Fin.castAdd m i) = (bW i : V) := by
    simp [bV', hbV_inl]
  have hbV'_repr_nat (v : V) (r : Fin m) :
      bV'.repr v (Fin.natAdd k r) = bV.repr v (Sum.inr r) := by
    simp [bV', finSumFinEquiv_symm_apply_natAdd]
  have hactV_cont' (v : V) (j : Fin (k + m)) :
      Continuous fun g : GL (Fin N) ℝ ↦ bV'.repr (actV g v) j := by
    simpa [bV'] using hactV_cont v (finSumFinEquiv.symm j)
  let bU_raw : Module.Basis (Set.powersetCard (Fin (k + m)) k) ℝ (⋀[ℝ]^k V) :=
    bV'.exteriorPower k
  let eU : Set.powersetCard (Fin (k + m)) k ≃
      Fin (Fintype.card (Set.powersetCard (Fin (k + m)) k)) := Fintype.equivFin _
  let M : ℕ := Fintype.card (Set.powersetCard (Fin (k + m)) k)
  let bU : Module.Basis (Fin M) ℝ (⋀[ℝ]^k V) := bU_raw.reindex eU
  let mapU (g : GL (Fin N) ℝ) : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V :=
    exteriorPower.map k (actV g)
  have hmapU_one : mapU 1 = LinearMap.id := by
    simp [mapU, hactV_one, exteriorPower.map_id]
  have hmapU_mul (g₁ g₂ : GL (Fin N) ℝ) :
      mapU (g₁ * g₂) = (mapU g₁).comp (mapU g₂) := by
    simp [mapU, hactV_mul, exteriorPower.map_comp]
  let ρ_mat (g : GL (Fin N) ℝ) : Matrix (Fin M) (Fin M) ℝ := LinearMap.toMatrix bU bU (mapU g)
  have hρ_mat_one : ρ_mat 1 = 1 := by
    simp [ρ_mat, hmapU_one]
  have hρ_mat_mul (g₁ g₂ : GL (Fin N) ℝ) :
      ρ_mat (g₁ * g₂) = ρ_mat g₁ * ρ_mat g₂ := by
    simp only [ρ_mat, hmapU_mul]
    exact LinearMap.toMatrix_comp bU bU bU (mapU g₁) (mapU g₂)
  have hρ_mat_cont : Continuous ρ_mat := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    let s : Set.powersetCard (Fin (k + m)) k := eU.symm a
    let t : Set.powersetCard (Fin (k + m)) k := eU.symm b
    have hentry (g : GL (Fin N) ℝ) : ρ_mat g a b =
        (Matrix.of fun i j : Fin k ↦
          bV'.repr (actV g (bV' (Set.powersetCard.ofFinEmbEquiv.symm t i)))
            (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
      have h1 : ρ_mat g a b = bU_raw.repr (mapU g (bU_raw t)) s := by
        simp [ρ_mat, LinearMap.toMatrix_apply, bU, s, t]
      rw [h1]
      change (bV'.exteriorPower k).repr
        (exteriorPower.map k (actV g) ((bV'.exteriorPower k) t)) s = _
      rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
        exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
        exteriorPower.ιMultiDual_apply_ιMulti]
      rfl
    rw [show (fun g : GL (Fin N) ℝ ↦ ρ_mat g a b) = fun g ↦
      (Matrix.of fun i j : Fin k ↦
        bV'.repr (actV g (bV' (Set.powersetCard.ofFinEmbEquiv.symm t i)))
          (Set.powersetCard.ofFinEmbEquiv.symm s j)).det from funext hentry]
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    exact hactV_cont' _ _
  let ρ : GL (Fin N) ℝ →ₜ* GL (Fin M) ℝ :=
    { toFun := fun g ↦
        ⟨ρ_mat g, ρ_mat g⁻¹, by rw [← hρ_mat_mul, mul_inv_cancel, hρ_mat_one],
          by rw [← hρ_mat_mul, inv_mul_cancel, hρ_mat_one]⟩
      map_one' := Units.ext hρ_mat_one
      map_mul' := fun g₁ g₂ ↦ Units.ext (hρ_mat_mul g₁ g₂)
      continuous_toFun := Units.continuous_iff.mpr
        ⟨hρ_mat_cont, hρ_mat_cont.comp continuous_inv⟩ }
  let castAddEmb : Fin k ↪o Fin (k + m) :=
    OrderEmbedding.ofStrictMono (Fin.castAdd m) (fun _ _ h ↦ h)
  let s₀ : Set.powersetCard (Fin (k + m)) k := Set.powersetCard.ofFinEmbEquiv castAddEmb
  have hs₀_symm (i : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s₀ i = Fin.castAdd m i := by
    change (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv castAddEmb)) i = _
    rw [Equiv.symm_apply_apply]
    rfl
  let v₀ : ⋀[ℝ]^k V := bU_raw s₀
  have hv₀_eq : v₀ = exteriorPower.ιMulti ℝ k (fun i : Fin k ↦ (bW i : V)) := by
    simp only [v₀, bU_raw, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1; ext i; simp [hs₀_symm, hbV'_cast]
  let u₀ : Fin M → ℝ := bU.repr v₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (eU s₀)
    simp [u₀, bU, v₀] at h1
  let p₀ : ProjSpace M := projOfVec u₀ hu₀_ne
  refine ⟨M, ρ, p₀, fun g ↦ ?_⟩
  rw [← hW_stab g]
  have hρu₀ : (ρ g).1.mulVec u₀ = bU.repr (mapU g v₀) := by
    change (LinearMap.toMatrix bU bU (mapU g)).mulVec (bU.repr v₀) = bU.repr (mapU g v₀)
    exact LinearMap.toMatrix_mulVec_repr bU bU (mapU g) v₀
  have hρu₀_ne : (ρ g).1.mulVec u₀ ≠ 0 := fun h0 ↦ hu₀_ne <| by
    have := congrArg (ρ g)⁻¹.1.mulVec h0
    simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using this
  have hproj_iff :
      glProjAct (ρ g) p₀ = p₀ ↔ ∃ c : ℝ, c ≠ 0 ∧ mapU g v₀ = c • v₀ := by
    rw [glProjAct_projOfVec (ρ g) hu₀_ne hρu₀_ne,
      projOfVec_eq_iff hρu₀_ne hu₀_ne, hρu₀]
    constructor
    · rintro ⟨c, hc, heq⟩
      refine ⟨c⁻¹, inv_ne_zero hc, bU.repr.injective ?_⟩
      ext a
      have ha := congrFun heq a
      simp only [u₀, Pi.smul_apply, smul_eq_mul] at ha
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ha, inv_mul_cancel_left₀ hc]
    · rintro ⟨c, hc, heq⟩
      refine ⟨c⁻¹, inv_ne_zero hc, funext fun a ↦ ?_⟩
      simp only [u₀, heq, map_smul, Pi.smul_apply, Finsupp.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ hc]
  rw [hproj_iff]
  have hrepr_mapU (s : Set.powersetCard (Fin (k + m)) k) :
      bU_raw.repr (mapU g v₀) s =
        (Matrix.of fun i j : Fin k ↦
          bV'.repr (actV g (bW i : V)) (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
    change (bV'.exteriorPower k).repr (exteriorPower.map k (actV g) v₀) s = _
    rw [hv₀_eq, exteriorPower.basis_repr_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  let A : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j : Fin k ↦ bV'.repr (actV g (bW i : V)) (Fin.castAdd m j)
  have hrepr_s₀ : bU_raw.repr (mapU g v₀) s₀ = A.det := by
    rw [hrepr_mapU s₀]; congr 1; ext i j; simp [A, hs₀_symm]
  have hactV_inj : Function.Injective (actV g) := fun x y hxy ↦ by
    have h := congrArg (actV g⁻¹) hxy
    simpa [← LinearMap.comp_apply, ← hactV_mul, hactV_one] using h
  constructor
  · rintro ⟨c, hc, hce⟩
    have hAdet : A.det = c := by
      have := congrArg (fun x ↦ bU_raw.repr x s₀) hce
      simpa [hrepr_s₀, v₀] using this
    have hmemW (i : Fin k) : actV g (bW i : V) ∈ W := by
      rw [hmem_W_iff]
      intro r
      rw [← hbV'_repr_nat]
      let br : Fin k → ℝ := fun l ↦ bV'.repr (actV g (bW l : V)) (Fin.natAdd k r)
      have hcramer_zero (j₀ : Fin k) : A.cramer br j₀ = 0 := by
        rw [Matrix.cramer_apply]
        let f : Fin k → Fin (k + m) := fun j ↦
          if j = j₀ then Fin.natAdd k r else Fin.castAdd m j
        have hf_inj : Function.Injective f := by
          intro j₁ j₂ h12
          by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
          · exact h1.trans h2.symm
          · simp only [f, h1, h2, ↓reduceIte] at h12
            have hval := congrArg Fin.val h12
            simp [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          · simp only [f, h1, h2, ↓reduceIte] at h12
            have hval := congrArg Fin.val h12
            simp [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          · simp only [f, h1, h2, ↓reduceIte] at h12
            exact Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h12)
        let t : Set.powersetCard (Fin (k + m)) k :=
          ⟨Finset.univ.image f, by
            rw [Set.powersetCard.mem_iff, Finset.card_image_of_injective _ hf_inj,
              Finset.card_fin]⟩
        have ht_ne : t ≠ s₀ := by
          intro hts
          have hmem : Fin.natAdd k r ∈ (t : Set (Fin (k + m))) := by
            change Fin.natAdd k r ∈ t.val
            exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, by simp [f]⟩
          rw [hts] at hmem
          have hmem' := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ _).mpr hmem
          obtain ⟨j, hj⟩ := hmem'
          rw [hs₀_symm] at hj
          have hval := congrArg Fin.val hj
          simp [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        have hrepr_t0 : bU_raw.repr (mapU g v₀) t = 0 := by
          have hv₀_t : bU_raw.repr v₀ t = 0 := by
            change bU_raw.repr (bU_raw s₀) t = 0
            rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne ht_ne]
          rw [hce, map_smul, Finsupp.smul_apply, smul_eq_mul, hv₀_t, mul_zero]
        have hrange_eq (j : Fin k) :
            ∃ l : Fin k, f l = Set.powersetCard.ofFinEmbEquiv.symm t j := by
          have hmem : Set.powersetCard.ofFinEmbEquiv.symm t j ∈ t :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, rfl⟩
          obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem
          exact ⟨l, hl⟩
        let σ_fun : Fin k → Fin k := fun j ↦ Classical.choose (hrange_eq j)
        have hσ_spec (j : Fin k) : f (σ_fun j) = Set.powersetCard.ofFinEmbEquiv.symm t j :=
          Classical.choose_spec (hrange_eq j)
        have hσ_inj : Function.Injective σ_fun := fun j₁ j₂ h12 ↦ by
          have := congrArg f h12
          rw [hσ_spec, hσ_spec] at this
          exact (Set.powersetCard.ofFinEmbEquiv.symm t).injective this
        let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σ_fun
          ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
        have hmat_eq : (Matrix.of fun l j : Fin k ↦
            bV'.repr (actV g (bW l : V)) (Set.powersetCard.ofFinEmbEquiv.symm t j)) =
            (A.updateCol j₀ br).submatrix id σ := by
          ext l j
          simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, ← hσ_spec j]
          change _ = (A.updateCol j₀ br) l (σ_fun j)
          by_cases hlj : σ_fun j = j₀
          · simp [f, br, hlj, Matrix.updateCol_self]
          · simp [f, A, hlj, Matrix.updateCol_ne]
        rw [hrepr_mapU t, hmat_eq, Matrix.det_permute'] at hrepr_t0
        have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        exact (mul_eq_zero.mp hrepr_t0).resolve_left hsign_ne
      have hcr_eq : A.cramer br = 0 := funext hcramer_zero
      have hsmul : A.det • br = 0 := by
        rw [← Matrix.mulVec_cramer, hcr_eq, Matrix.mulVec_zero]
      have hbr0 : br = 0 := (smul_eq_zero.mp hsmul).resolve_left (hAdet ▸ hc)
      exact congrFun hbr0 i
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Submodule.equivMapOfInjective (actV g) hactV_inj W).finrank_eq.symm
    rintro _ ⟨w, hw, rfl⟩
    have hw_sum : w = ∑ i : Fin k, bW.repr ⟨w, hw⟩ i • (bW i : V) := by
      have h1 : (⟨w, hw⟩ : W) = ∑ i : Fin k, bW.repr ⟨w, hw⟩ i • bW i :=
        (bW.sum_repr ⟨w, hw⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1
    rw [hw_sum, map_sum]
    exact W.sum_mem fun i _ ↦ by
      rw [map_smul]; exact W.smul_mem _ (hmemW i)
  · intro hmapW
    have hmap_eq : mapU g v₀ = A.det • v₀ := by
      apply bU_raw.repr.injective
      ext s
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hs : s = s₀
      · subst hs; simp [hrepr_s₀, v₀]
      · have hv₀_s : bU_raw.repr v₀ s = 0 := by
          change bU_raw.repr (bU_raw s₀) s = 0
          rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hs]
        rw [hv₀_s, mul_zero, hrepr_mapU s]
        obtain ⟨x, hxs, hxs₀⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s s₀).mp hs
        obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hxs
        refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
        simp only [Matrix.of_apply, hj]
        cases hfx : finSumFinEquiv.symm x with
        | inl l =>
          exfalso; apply hxs₀
          have hxe : x = Fin.castAdd m l := by
            have := congrArg finSumFinEquiv hfx
            simpa [finSumFinEquiv_apply_left] using this
          exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ x).mp
            ⟨l, by rw [hs₀_symm, hxe]⟩
        | inr r =>
          have hxe : x = Fin.natAdd k r := by
            have := congrArg finSumFinEquiv hfx
            simpa [finSumFinEquiv_apply_right] using this
          rw [hxe, hbV'_repr_nat]
          have hmem : actV g (bW i : V) ∈ W := by
            have hw' : actV g (bW i : V) ∈ W.map (actV g) := ⟨(bW i : V), (bW i).2, rfl⟩
            rwa [hmapW] at hw'
          exact (hmem_W_iff _).mp hmem r
    have hAdet_ne : A.det ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hmap_eq
      have hv₀_0 : v₀ = 0 := by
        have := congrArg (mapU g⁻¹) hmap_eq
        simpa [← LinearMap.comp_apply, ← hmapU_mul, hmapU_one] using this
      exact hu₀_ne (by simp [u₀, hv₀_0])
    exact ⟨A.det, hAdet_ne, hmap_eq⟩

end Dynamics
