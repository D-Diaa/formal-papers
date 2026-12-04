module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriChart

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local Implicit Frames, Cramer Derivations, and Jet Vanishing

Local implicit equation frames, Cramer tangent derivations, Picard-Newton polynomial jets, and the
Jet Vanishing Criterion at a smooth normalized point $[e_0] \in X \subseteq \mathbb{P}^5_K$.

## Main definitions

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.IsLocalImplicitFrame`: normalized local implicit
  equation triple $f = (f_0, f_1, f_2) \in I(X_{\mathrm{aff}})^3$ at the origin.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.jacW`, `cramerVec`, `cramerDeriv`: normal Jacobian
  matrix, Cramer tangent vector fields, and Cramer derivations preserving $I(X_{\mathrm{aff}})$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.jetW`: Picard-Newton polynomial jet sequence.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_localImplicitFrame`: existence of a local
  implicit frame at the normalized origin.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.affineTangentSpace_affLift_eq` and
  `cramerDeriv_mem_affIdeal`: Cramer tangent basis and derivation invariance of
  $I(X_{\mathrm{aff}})$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.mem_affIdeal_iff_forall_jetW`: Jet Vanishing Criterion
  via Krull's intersection theorem (`Ideal.iInf_pow_eq_bot_of_isDomain`).

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section ImplicitFrameAndJets

/-- Local implicit equation frame $f = (f_0, f_1, f_2) \in I(X_{\mathrm{aff}})^3$ at the origin:
$f_b(0) = 0$, $(\partial_{u_i} f_b)(0) = 0$, and $(\partial_{w_c} f_b)(0) = \delta_{bc}$. -/
@[expose]
def IsLocalImplicitFrame (K : Type*) [Field K] (X : Set (ℙ K (Fin 6 → K)))
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) : Prop :=
  (∀ b : Fin 3, f b ∈ affIdeal K X) ∧
    (∀ b : Fin 3, eval 0 (f b) = 0) ∧
    (∀ (b : Fin 3) (i : Fin 2), eval 0 (pderiv (Sum.inl i) (f b)) = 0) ∧
    (∀ b c : Fin 3, eval 0 (pderiv (Sum.inr c) (f b)) = if b = c then 1 else 0)

/-- Every element of $I(X_{\mathrm{aff}})$ has vanishing $u$-partial derivatives at the normalized
origin. -/
theorem eval_zero_pderiv_inl_of_mem_affIdeal {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {g : MvPolynomial (Fin 2 ⊕ Fin 3) K} (hg : g ∈ affIdeal K X) (i : Fin 2) :
    eval 0 (pderiv (Sum.inl i) g) = 0 := by
  let H := homogPoly g.totalDegree g
  have hH_mem : H ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) :=
    (dehomAlgHom_mem_affIdeal_iff hX (isHomogeneous_homogPoly le_rfl)).mp
      (by simpa [H] using hg)
  have he0 : (Pi.single 0 (1 : K) : Fin 6 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hzar : (Pi.single (liftIdx (Sum.inl i)) (1 : K) : Fin 6 → K) ∈
      MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) ↦ f.1)
        (Pi.single 0 1) := by
    rw [← Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X he0 rfl]
    change _ ∈ (Projectivization.affineTangentSpace X
      (Projectivization.mk K (Pi.single 0 1) he0) : Set (Fin 6 → K))
    rw [hX.2.2 he0]
    fin_cases i <;> simp
  rw [MvPolynomial.mem_zariskiTangentSubspace_iff] at hzar
  have hrow := congrFun hzar ⟨H, hH_mem⟩
  simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hrow
  have hg_eq : g = dehomAlgHom K H := (dehomAlgHom_homogPoly g.totalDegree g).symm
  rw [hg_eq, pderiv_dehomAlgHom, eval_dehomAlgHom, affLift_zero, hrow]

/-- Existence of a normalized local implicit equation frame at the origin of $X_{\mathrm{aff}}$. -/
theorem exists_localImplicitFrame {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    (hX : IsNormalizedSeveriAtOrigin K X) :
    ∃ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K, IsLocalImplicitFrame K X f := by
  let Lw : ↥(affIdeal K X) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun g c ↦ eval 0 (pderiv (Sum.inr c) g.1)
      map_add' := fun _ _ ↦ by ext c; simp
      map_smul' := fun _ _ ↦ by ext c; simp }
  have hsurj : LinearMap.range Lw = ⊤ := by
    by_contra hne_top
    have hlt : Module.finrank K ↥(LinearMap.range Lw) < 3 := by
      have hlt_top : LinearMap.range Lw < ⊤ := lt_top_iff_ne_top.mpr hne_top
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt_top
      rwa [finrank_top, Module.finrank_fin_fun] at h1
    let r := Module.finrank K ↥(LinearMap.range Lw)
    have : Module.Free K ↥(LinearMap.range Lw) := Module.Free.of_divisionRing K _
    obtain ⟨br⟩ : Nonempty (Module.Basis (Fin r) K ↥(LinearMap.range Lw)) :=
      ⟨Module.finBasisOfFinrankEq K _ rfl⟩
    let pairMap : (Fin 3 → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun w j ↦ ∑ c : Fin 3, (br j).1 c * w c
        map_add' := fun _ _ ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext j; simp [Finset.mul_sum, mul_left_comm] }
    have hker_ne : LinearMap.ker pairMap ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker pairMap
      have hle : Module.finrank K ↥(LinearMap.range pairMap) ≤ r :=
        (Submodule.finrank_le _).trans (by simp [r])
      rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      omega
    obtain ⟨w, hw_ker, hw0⟩ : ∃ w ∈ LinearMap.ker pairMap, w ≠ 0 := by
      by_contra hall0; push Not at hall0
      exact hker_ne (eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall0 x hx)
    have hperp : ∀ g : ↥(affIdeal K X), ∑ c : Fin 3, Lw g c * w c = 0 := fun g ↦ by
      have hmem : Lw g ∈ LinearMap.range Lw := ⟨g, rfl⟩
      have hexp := br.sum_repr ⟨Lw g, hmem⟩
      have hval : Lw g = ∑ j : Fin r, br.repr ⟨Lw g, hmem⟩ j • (br j).1 := by
        have hv := congrArg (LinearMap.range Lw).subtype hexp.symm
        simpa only [Submodule.coe_subtype, map_sum, map_smul] using hv
      rw [hval]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hzero_j : ∀ j : Fin r, ∑ c : Fin 3, br.repr ⟨Lw g, hmem⟩ j * (br j).1 c * w c =
          br.repr ⟨Lw g, hmem⟩ j * pairMap w j := fun j ↦ by
        simp only [pairMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]; congr 1; ext c; ring
      simp [hzero_j, LinearMap.mem_ker.mp hw_ker]
    have he0 : (Pi.single 0 (1 : K) : Fin 6 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    let zw : Fin 6 → K := ![0, 0, 0, w 0, w 1, w 2]
    have hzw_mem : zw ∈ Projectivization.affineTangentSpace X
        (Projectivization.mk K (Pi.single 0 1) he0) := by
      rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X he0 rfl,
        MvPolynomial.mem_zariskiTangentSubspace_iff]
      ext ⟨F, hF⟩
      simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply,
        Fin.sum_univ_six, zw, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      have hF_aff : dehomAlgHom K F ∈ affIdeal K X := dehomAlgHom_mem_affIdeal hF
      have hp3 : eval (Pi.single 0 1) (pderiv 3 F) =
          Lw ⟨dehomAlgHom K F, hF_aff⟩ 0 := by
        change _ = eval 0 (pderiv (Sum.inr 0) (dehomAlgHom K F))
        rw [pderiv_dehomAlgHom, eval_dehomAlgHom, affLift_zero]; rfl
      have hp4 : eval (Pi.single 0 1) (pderiv 4 F) =
          Lw ⟨dehomAlgHom K F, hF_aff⟩ 1 := by
        change _ = eval 0 (pderiv (Sum.inr 1) (dehomAlgHom K F))
        rw [pderiv_dehomAlgHom, eval_dehomAlgHom, affLift_zero]; rfl
      have hp5 : eval (Pi.single 0 1) (pderiv 5 F) =
          Lw ⟨dehomAlgHom K F, hF_aff⟩ 2 := by
        change _ = eval 0 (pderiv (Sum.inr 2) (dehomAlgHom K F))
        rw [pderiv_dehomAlgHom, eval_dehomAlgHom, affLift_zero]; rfl
      rw [hp3, hp4, hp5]
      simpa [Fin.sum_univ_three] using hperp ⟨dehomAlgHom K F, hF_aff⟩
    change zw ∈ (Projectivization.affineTangentSpace X
      (Projectivization.mk K (Pi.single 0 1) he0) : Set (Fin 6 → K)) at hzw_mem
    rw [hX.2.2 he0] at hzw_mem
    apply hw0; ext c; fin_cases c
    · exact hzw_mem.1
    · exact hzw_mem.2.1
    · exact hzw_mem.2.2
  have hex : ∀ b : Fin 3, ∃ g : ↥(affIdeal K X), Lw g = Pi.single b 1 := fun b ↦
    LinearMap.mem_range.mp (hsurj.symm ▸ Submodule.mem_top)
  choose g hg using hex
  refine ⟨fun b ↦ (g b).1, fun b ↦ (g b).2, fun b ↦ ?_,
    fun b i ↦ eval_zero_pderiv_inl_of_mem_affIdeal hX (g b).2 i, fun b c ↦ ?_⟩
  · simpa [aeval_eq_eval] using
      MvPolynomial.mem_vanishingIdeal_iff.mp (g b).2 0 (zero_mem_affChart hX)
  · have hbc := congrFun (hg b) c
    simpa [Lw, Pi.single_apply, eq_comm] using hbc

/-- The $3 \times 3$ normal Jacobian matrix $J_w(f)_{b, c} = \partial_{w_c} f_b$. -/
@[expose]
noncomputable def jacW {K : Type*} [CommSemiring K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2 ⊕ Fin 3) K) :=
  Matrix.of fun b c ↦ pderiv (Sum.inr c) (f b)

/-- Matrix entry of `jacW f` at $(b, c)$. -/
@[simp]
theorem jacW_apply {K : Type*} [CommSemiring K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (b c : Fin 3) :
    jacW f b c = pderiv (Sum.inr c) (f b) :=
  rfl

/-- Polynomial Cramer tangent vector field in direction $u_i$ ($i \in \{0, 1\}$). -/
@[expose]
noncomputable def cramerVec {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (i : Fin 2) :
    Fin 2 ⊕ Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K
  | Sum.inl j => if j = i then (jacW f).det else 0
  | Sum.inr c => -∑ b : Fin 3, (jacW f).adjugate c b * pderiv (Sum.inl i) (f b)

/-- Tangential `Sum.inl j` component of `cramerVec f i`. -/
@[simp]
theorem cramerVec_inl {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (i j : Fin 2) :
    cramerVec f i (Sum.inl j) = if j = i then (jacW f).det else 0 :=
  rfl

/-- Normal `Sum.inr c` component of `cramerVec f i`. -/
@[simp]
theorem cramerVec_inr {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (i : Fin 2) (c : Fin 3) :
    cramerVec f i (Sum.inr c) =
      -∑ b : Fin 3, (jacW f).adjugate c b * pderiv (Sum.inl i) (f b) :=
  rfl

/-- Cramer derivation $D_i(G) = \sum_k \mathrm{cramerVec}_i(k) \partial_k G$ on $K[u, w]$. -/
@[expose]
noncomputable def cramerDeriv {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (i : Fin 2)
    (G : MvPolynomial (Fin 2 ⊕ Fin 3) K) : MvPolynomial (Fin 2 ⊕ Fin 3) K :=
  ∑ k : Fin 2 ⊕ Fin 3, cramerVec f i k * pderiv k G

/-- At the normalized origin, $\det J_w(f)(0) = 1$ for any local implicit frame $f$. -/
theorem eval_zero_jacW_det {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f) :
    eval 0 (jacW f).det = 1 := by
  rw [RingHom.map_det]
  have h1 : (eval 0).mapMatrix (jacW f) = 1 := by
    ext b c
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, jacW_apply, hf.2.2.2 b c, Matrix.one_apply]
  rw [h1, det_one]

/-- At the normalized origin, `cramerVec f i (Sum.inr c)` vanishes. -/
theorem eval_zero_cramerVec_inr {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (i : Fin 2) (c : Fin 3) :
    eval 0 (cramerVec f i (Sum.inr c)) = 0 := by
  rw [cramerVec_inr, map_neg, map_sum,
    Finset.sum_eq_zero fun b _ ↦ by rw [eval_mul, hf.2.2.1 b i, mul_zero], neg_zero]

/-- At the normalized origin, $\partial_{u_j}(\mathrm{cramerVec}_i(\mathrm{inr}\,c))(0) =
-\partial_{u_j}\partial_{u_i} f_c(0)$. -/
theorem eval_zero_pderiv_inl_cramerVec_inr {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (j i : Fin 2) (c : Fin 3) :
    eval 0 (pderiv (Sum.inl j) (cramerVec f i (Sum.inr c))) =
      -eval 0 (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c))) := by
  have hadj0 : ∀ d : Fin 3, eval 0 ((jacW f).adjugate c d) = if c = d then 1 else 0 := by
    intro d
    have hmat : (eval (0 : Fin 2 ⊕ Fin 3 → K)).mapMatrix (jacW f) = 1 := by
      ext r s
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, jacW_apply, hf.2.2.2 r s, Matrix.one_apply]
    have hentry := congrFun (congrFun (RingHom.map_adjugate (eval 0) (jacW f)) c) d
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hmat, adjugate_one, Matrix.one_apply] at hentry
    exact hentry
  rw [cramerVec_inr, map_neg, map_neg, map_sum, map_sum]
  have hterm : ∀ d : Fin 3,
      eval 0 (pderiv (Sum.inl j) ((jacW f).adjugate c d * pderiv (Sum.inl i) (f d))) =
        if c = d then eval 0 (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f d))) else 0 := fun d ↦ by
    rw [pderiv_mul, eval_add, eval_mul, eval_mul, hf.2.2.1 d i, mul_zero, zero_add, hadj0 d]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq Finset.univ c]
  simp

/-- Explicit basis of $\widehat{T}_{[\mathrm{affLift}(u, w)]} X$ wherever $\det J_w(f)(u, w) \neq
0$. -/
theorem affineTangentSpace_affLift_eq {K : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    {uw : Fin 2 ⊕ Fin 3 → K} (huw : uw ∈ affChart X) (hdet : eval uw (jacW f).det ≠ 0)
    (hlift0 : affLift uw ≠ 0) :
    let vtan : Fin 2 → Fin 6 → K := fun i ↦
      ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
        (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 0)),
        (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 1)),
        (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 2))]
    Projectivization.affineTangentSpace X (Projectivization.mk K (affLift uw) hlift0) =
      Submodule.span K {affLift uw, vtan 0, vtan 1} := by
  intro vtan
  let p := Projectivization.mk K (affLift uw) hlift0
  have hpX : p ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hlift0).mp huw
  have hcone_mem : affLift uw ∈ Projectivization.affineTangentSpace X p := by
    have hrep := Projectivization.rep_mem_affineTangentSpace (hX.1.1.symm ▸ hpX)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp p.mk_rep
    have hc0 : c ≠ 0 := fun h0 ↦ p.rep_ne_zero (by rw [← hc, h0, zero_smul])
    have heq : affLift uw = c⁻¹ • p.rep := by rw [← hc, inv_smul_smul₀ hc0]
    rw [heq]; exact Submodule.smul_mem _ _ hrep
  let S := Submodule.span K {affLift uw, vtan 0, vtan 1}
  have hle : Projectivization.affineTangentSpace X p ≤ S := by
    intro z hz
    let z' : Fin 6 → K := z - z 0 • affLift uw
    have hz'_mem : z' ∈ Projectivization.affineTangentSpace X p :=
      Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hcone_mem)
    rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hlift0 rfl,
      MvPolynomial.mem_zariskiTangentSubspace_iff] at hz'_mem
    have hz'0 : z' 0 = 0 := by
      change z 0 - z 0 * affLift uw 0 = 0
      simp
    have hf_eq : ∀ b : Fin 3,
        ∑ d : Fin 3, eval uw ((jacW f) b d) * z' (liftIdx (Sum.inr d)) =
          -(eval uw (pderiv (Sum.inl 0) (f b)) * z' 1 +
            eval uw (pderiv (Sum.inl 1) (f b)) * z' 2) := fun b ↦ by
      let Fb := homogPoly (f b).totalDegree (f b)
      have hFb : Fb ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) :=
        (dehomAlgHom_mem_affIdeal_iff hX (isHomogeneous_homogPoly le_rfl)).mp
          (by simpa [Fb] using hf.1 b)
      have hrow := congrFun hz'_mem ⟨Fb, hFb⟩
      simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply,
        Fin.sum_univ_six, hz'0, mul_zero, zero_add] at hrow
      have hp_eq : ∀ k : Fin 2 ⊕ Fin 3,
          eval (affLift uw) (pderiv (liftIdx k) Fb) = eval uw (pderiv k (f b)) := fun k ↦ by
        rw [← eval_dehomAlgHom, ← pderiv_dehomAlgHom, dehomAlgHom_homogPoly]
      have h1 := hp_eq (Sum.inl 0); have h2 := hp_eq (Sum.inl 1)
      have h3 := hp_eq (Sum.inr 0); have h4 := hp_eq (Sum.inr 1); have h5 := hp_eq (Sum.inr 2)
      simp only [liftIdx_inl_zero, liftIdx_inl_one, liftIdx_inr_zero, liftIdx_inr_one,
        liftIdx_inr_two] at h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5] at hrow
      simp only [Fin.sum_univ_three, jacW_apply, liftIdx_inr_zero, liftIdx_inr_one,
        liftIdx_inr_two]
      linear_combination hrow
    have hsolve : ∀ c : Fin 3,
        z' (liftIdx (Sum.inr c)) =
          z' 1 * ((eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f 0 (Sum.inr c))) +
            z' 2 * ((eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f 1 (Sum.inr c))) := fun c ↦ by
      have hadj_mul := congrFun (congrFun (Matrix.adjugate_mul (jacW f)) c) c
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at hadj_mul
      have hadj_off : ∀ d : Fin 3, d ≠ c →
          eval uw (∑ b : Fin 3, (jacW f).adjugate c b * (jacW f) b d) = 0 := fun d hdc ↦ by
        have h := congrFun (congrFun (Matrix.adjugate_mul (jacW f)) c) d
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hdc.symm, ↓reduceIte,
          smul_eq_mul, mul_zero] at h
        rw [h, map_zero]
      have hsum_c : eval uw (jacW f).det * z' (liftIdx (Sum.inr c)) =
          ∑ b : Fin 3, eval uw ((jacW f).adjugate c b) *
            (∑ d : Fin 3, eval uw ((jacW f) b d) * z' (liftIdx (Sum.inr d))) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hterm : ∀ d : Fin 3,
            (∑ b : Fin 3, eval uw ((jacW f).adjugate c b) * eval uw ((jacW f) b d) *
              z' (liftIdx (Sum.inr d))) =
            eval uw (∑ b : Fin 3, (jacW f).adjugate c b * (jacW f) b d) *
              z' (liftIdx (Sum.inr d)) := fun d ↦ by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [map_mul]
        simp_rw [hterm]
        rw [Finset.sum_eq_single c
          (fun d _ hdc ↦ by rw [hadj_off d hdc, zero_mul]) (by simp), hadj_mul]
      simp_rw [hf_eq] at hsum_c
      have hcram : ∑ b : Fin 3, eval uw ((jacW f).adjugate c b) *
          -(eval uw (pderiv (Sum.inl 0) (f b)) * z' 1 +
            eval uw (pderiv (Sum.inl 1) (f b)) * z' 2) =
          z' 1 * eval uw (cramerVec f 0 (Sum.inr c)) +
            z' 2 * eval uw (cramerVec f 1 (Sum.inr c)) := by
        simp only [cramerVec_inr, map_neg, map_add, eval_mul, Fin.sum_univ_three]
        ring
      rw [hcram] at hsum_c
      have hinv := congrArg ((eval uw (jacW f).det)⁻¹ * ·) hsum_c
      rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul] at hinv
      rw [hinv]; ring
    have hz_decomp : z = z 0 • affLift uw + z' 1 • vtan 0 + z' 2 • vtan 1 := by
      let z1 := z' 1
      let z2 := z' 2
      have hz'_eq : z' = z1 • vtan 0 + z2 • vtan 1 := by
        ext j
        have hc0 := hsolve 0; have hc1 := hsolve 1; have hc2 := hsolve 2
        simp only [liftIdx_inr_zero, liftIdx_inr_one, liftIdx_inr_two] at hc0 hc1 hc2
        fin_cases j
        · simp [vtan, hz'0]
        · simp [vtan, z1]
        · simp [vtan, z2]
        · simpa [vtan, z1, z2] using hc0
        · simpa [vtan, z1, z2] using hc1
        · simpa [vtan, z1, z2] using hc2
      calc z = z 0 • affLift uw + z' := by simp [z']
        _ = z 0 • affLift uw + z1 • vtan 0 + z2 • vtan 1 := by rw [hz'_eq, add_assoc]
    rw [hz_decomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hS_le3 : Module.finrank K S ≤ 3 := by
    have hgen : S ≤ Submodule.span K (Set.range ![affLift uw, vtan 0, vtan 1]) :=
      Submodule.span_mono fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [← Fintype.range_linearCombination] at hgen
    exact (Submodule.finrank_mono hgen).trans ((LinearMap.finrank_range_le _).trans (by simp))
  have hT_eq3 : Module.finrank K ↥(Projectivization.affineTangentSpace X p) = 3 :=
    hX.1.2.2.2.2.2.1 p hpX
  have hdim_eq : Module.finrank K ↥(Projectivization.affineTangentSpace X p) = Module.finrank K S :=
    le_antisymm (Submodule.finrank_mono hle) (hS_le3.trans hT_eq3.symm.le)
  exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq

/-- The Cramer derivations $D_0, D_1$ preserve the affine vanishing ideal $I(X_{\mathrm{aff}})$. -/
theorem cramerDeriv_mem_affIdeal {K : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (i : Fin 2) {G : MvPolynomial (Fin 2 ⊕ Fin 3) K} (hG : G ∈ affIdeal K X) :
    cramerDeriv f i G ∈ affIdeal K X := by
  have hdet_not : (jacW f).det ∉ affIdeal K X := fun hm ↦ by
    have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX)
    rw [aeval_eq_eval, eval_zero_jacW_det hf] at h0
    exact one_ne_zero h0
  have hmul : (jacW f).det * cramerDeriv f i G ∈ affIdeal K X :=
    MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
      rw [aeval_eq_eval, eval_mul]
      by_cases hdet : eval uw (jacW f).det = 0
      · simp [hdet]
      · have hlift0 : affLift uw ≠ 0 := affLift_ne_zero uw
        have htan := affineTangentSpace_affLift_eq hX hf huw hdet hlift0
        let vtan_i : Fin 6 → K :=
          ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
            (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 0)),
            (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 1)),
            (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 2))]
        have hv_mem : vtan_i ∈ Projectivization.affineTangentSpace X
            (Projectivization.mk K (affLift uw) hlift0) := by
          rw [htan]
          fin_cases i
          · exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · exact Submodule.subset_span (Or.inr (Or.inr rfl))
        rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hlift0 rfl,
          MvPolynomial.mem_zariskiTangentSubspace_iff] at hv_mem
        let FG := homogPoly G.totalDegree G
        have hFG : FG ∈ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) :=
          (dehomAlgHom_mem_affIdeal_iff hX (isHomogeneous_homogPoly le_rfl)).mp
            (by simpa [FG] using hG)
        have hrow := congrFun hv_mem ⟨FG, hFG⟩
        simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply,
          Fin.sum_univ_six] at hrow
        have hv0 : vtan_i 0 = 0 := rfl
        have hv1 : vtan_i 1 = if 0 = i then 1 else 0 := rfl
        have hv2 : vtan_i 2 = if 1 = i then 1 else 0 := rfl
        have hv3 : vtan_i 3 = (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 0)) := rfl
        have hv4 : vtan_i 4 = (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 1)) := rfl
        have hv5 : vtan_i 5 = (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 2)) := rfl
        rw [hv0, hv1, hv2, hv3, hv4, hv5, mul_zero, zero_add] at hrow
        have hp_eq : ∀ k : Fin 2 ⊕ Fin 3,
            eval (affLift uw) (pderiv (liftIdx k) FG) = eval uw (pderiv k G) := fun k ↦ by
          rw [← eval_dehomAlgHom, ← pderiv_dehomAlgHom, dehomAlgHom_homogPoly]
        have h1 := hp_eq (Sum.inl 0); have h2 := hp_eq (Sum.inl 1)
        have h3 := hp_eq (Sum.inr 0); have h4 := hp_eq (Sum.inr 1); have h5 := hp_eq (Sum.inr 2)
        simp only [liftIdx_inl_zero, liftIdx_inl_one, liftIdx_inr_zero, liftIdx_inr_one,
          liftIdx_inr_two] at h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5] at hrow
        have hsc := congrArg (eval uw (jacW f).det * ·) hrow
        rw [mul_zero] at hsc
        have heq_cram : eval uw (cramerDeriv f i G) = 0 := by
          rw [cramerDeriv, map_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
          simp only [map_mul, cramerVec_inl]
          fin_cases i
          · dsimp only [Fin.zero_eta] at hsc ⊢
            simp only [↓reduceIte, Fin.isValue, one_ne_zero, map_zero] at hsc ⊢
            linear_combination (norm := skip) hsc
            field_simp [hdet]; ring
          · dsimp only [Fin.mk_one] at hsc ⊢
            simp only [↓reduceIte, Fin.isValue, zero_ne_one, map_zero] at hsc ⊢
            linear_combination (norm := skip) hsc
            field_simp [hdet]; ring
        rw [heq_cram, mul_zero]
  exact ((isPrime_affIdeal hX).mem_or_mem hmul).resolve_left hdet_not

/-- Picard-Newton polynomial jet sequence $w^{(k)} : \mathrm{Fin}\,3 \to K[u_0, u_1]$. -/
@[expose]
noncomputable def jetW {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    ℕ → Fin 3 → MvPolynomial (Fin 2) K
  | 0 => 0
  | k + 1 => fun b ↦ jetW f k b - aeval (Sum.elim MvPolynomial.X (jetW f k)) (f b)

/-- Base step $w^{(0)} = 0$ of `jetW`. -/
@[simp]
theorem jetW_zero {K : Type*} [CommRing K] (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    jetW f 0 = 0 :=
  rfl

/-- Picard-Newton step $w^{(k+1)}_b = w^{(k)}_b - f_b(u, w^{(k)})$ of `jetW`. -/
@[simp]
theorem jetW_succ {K : Type*} [CommRing K] (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K)
    (k : ℕ) (b : Fin 3) :
    jetW f (k + 1) b = jetW f k b - aeval (Sum.elim MvPolynomial.X (jetW f k)) (f b) :=
  rfl

private lemma hasMinDeg_two_sub_X_inr {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (b : Fin 3) : HasMinDeg 2 (f b - MvPolynomial.X (Sum.inr b)) := by
  let r := f b - MvPolynomial.X (Sum.inr b)
  have hr0 : eval 0 r = 0 := by
    dsimp only [r]; rw [map_sub, hf.2.1 b]; simp
  have hrp : ∀ k : Fin 2 ⊕ Fin 3, eval 0 (pderiv k r) = 0 := by
    rintro (i | c)
    · dsimp only [r]; rw [map_sub, map_sub, hf.2.2.1 b i]; simp [pderiv_X]
    · dsimp only [r]; rw [map_sub, map_sub, hf.2.2.2 b c, pderiv_X]; simp [Pi.single_apply]
  intro s hs
  have hpos : 1 ≤ s.sum fun _ e ↦ e :=
    (hasMinDeg_one_iff_eval_zero r).mpr hr0 s hs
  by_contra hlt2
  have heq1 : (s.sum fun _ e ↦ e) = 1 := by omega
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at heq1
  obtain ⟨k, -, hk_ne⟩ : ∃ k ∈ Finset.univ, s k ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  have hrest : ∀ l : Fin 2 ⊕ Fin 3, l ≠ k → s l = 0 := fun l hlk ↦ by
    have h1 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ k)
    have hsk1 : 1 ≤ s k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have hsum0 : ∑ m ∈ Finset.univ.erase k, s m = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp hsum0) l (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
  have hsk_eq1 : s k = 1 := by
    have h1 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ k)
    rw [Finset.sum_eq_zero fun l hl ↦ hrest l (Finset.mem_erase.mp hl).1, add_zero] at h1
    exact h1.trans heq1
  have hs_single : s = Finsupp.single k 1 := Finsupp.ext fun l ↦ by
    by_cases hlk : l = k
    · subst hlk; simp [hsk_eq1]
    · simp [Finsupp.single_eq_of_ne hlk, hrest l hlk]
  have hp0 := hrp k
  rw [MvPolynomial.eval_zero] at hp0
  change (pderiv k r).coeff 0 = 0 at hp0
  rw [MvPolynomial.coeff_pderiv, zero_add] at hp0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at hp0
  exact (mem_support_iff.mp hs) (hs_single ▸ hp0)

/-- Every Picard-Newton iterate `jetW f k b` has minimal degree at least $2$. -/
theorem hasMinDeg_jetW_two {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (k : ℕ) (b : Fin 3) : HasMinDeg 2 (jetW f k b) := by
  induction k generalizing b with
  | zero => exact hasMinDeg_zero_right 2
  | succ k ih =>
    have hstep : jetW f (k + 1) b =
        -aeval (Sum.elim MvPolynomial.X (jetW f k)) (f b - MvPolynomial.X (Sum.inr b)) := by
      simp only [jetW_succ, map_sub, aeval_X, Sum.elim_inr]; ring
    rw [hstep]
    refine hasMinDeg_neg (hasMinDeg_aeval ?_ (hasMinDeg_two_sub_X_inr hf b))
    rintro (i | c)
    · exact (hasMinDeg_one_iff_eval_zero _).mpr (by simp)
    · exact hasMinDeg_mono (by decide) (ih c)

/-- At step $k$, $f_b(u, w^{(k)}(u))$ has minimal degree at least $k + 2$. -/
theorem hasMinDeg_aeval_jetW_f {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (k : ℕ) (b : Fin 3) :
    HasMinDeg (k + 2) (aeval (Sum.elim MvPolynomial.X (jetW f k)) (f b)) := by
  induction k generalizing b with
  | zero =>
    have heq : aeval (Sum.elim MvPolynomial.X (jetW f 0)) (f b) =
        aeval (Sum.elim MvPolynomial.X 0) (f b - MvPolynomial.X (Sum.inr b)) := by
      simp
    rw [heq]
    refine hasMinDeg_aeval ?_ (hasMinDeg_two_sub_X_inr hf b)
    rintro (i | _)
    · exact (hasMinDeg_one_iff_eval_zero _).mpr (by simp)
    · exact hasMinDeg_zero_right 1
  | succ k ih =>
    let r := f b - MvPolynomial.X (Sum.inr b)
    let w₁ := jetW f k
    let w₂ := jetW f (k + 1)
    have hd : ∀ c : Fin 3, HasMinDeg (k + 2) (w₂ c - w₁ c) := fun c ↦ by
      have hsub : w₂ c - w₁ c = -aeval (Sum.elim MvPolynomial.X w₁) (f c) := by
        simp [w₂, w₁]
      rw [hsub]; exact hasMinDeg_neg (ih c)
    have hrew : aeval (Sum.elim MvPolynomial.X w₂) (f b) =
        (aeval (Sum.elim MvPolynomial.X w₂) r - aeval (Sum.elim MvPolynomial.X w₁) r -
          ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) r) *
            (w₂ c - w₁ c)) +
        ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) r) *
          (w₂ c - w₁ c) := by
      have hw₂_def : w₂ b = w₁ b - aeval (Sum.elim MvPolynomial.X w₁) (f b) := rfl
      dsimp only [r]
      simp only [map_sub, aeval_X, Sum.elim_inr]
      linear_combination hw₂_def
    rw [hrew]
    have hrem : HasMinDeg (k + 3)
        (aeval (Sum.elim MvPolynomial.X w₂) r - aeval (Sum.elim MvPolynomial.X w₁) r -
          ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) r) *
            (w₂ c - w₁ c)) :=
      hasMinDeg_mono (by omega) (hasMinDeg_taylor_inr hd r)
    have hlin : HasMinDeg (k + 3)
        (∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) r) *
          (w₂ c - w₁ c)) := by
      refine hasMinDeg_sum Finset.univ _ fun c _ ↦ ?_
      have hp1 : HasMinDeg 1 (pderiv (Sum.inr c) r) :=
        hasMinDeg_pderiv (Sum.inr c) (hasMinDeg_two_sub_X_inr hf b)
      have haev1 : HasMinDeg 1 (aeval (Sum.elim MvPolynomial.X w₁) (pderiv (Sum.inr c) r)) := by
        refine hasMinDeg_aeval ?_ hp1
        rintro (i | c')
        · exact (hasMinDeg_one_iff_eval_zero _).mpr (by simp)
        · exact hasMinDeg_mono (by decide) (hasMinDeg_jetW_two hf k c')
      rw [show k + 3 = 1 + (k + 2) by omega]
      exact hasMinDeg_mul haev1 (hd c)
    exact hasMinDeg_add hrem hlin

/-- Consecutive jet increments $w^{(k+1)}_b - w^{(k)}_b$ have minimal degree at least $k + 2$. -/
theorem hasMinDeg_jetW_sub {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (k : ℕ) (b : Fin 3) : HasMinDeg (k + 2) (jetW f (k + 1) b - jetW f k b) := by
  have hsub : jetW f (k + 1) b - jetW f k b =
      -aeval (Sum.elim MvPolynomial.X (jetW f k)) (f b) := by
    simp
  rw [hsub]; exact hasMinDeg_neg (hasMinDeg_aeval_jetW_f hf k b)

/-- Chain rule for partial differentiation of $H(u, w(u))$ on $K[u_0, u_1]$. -/
theorem pderiv_aeval_sum_elim {K : Type*} [CommRing K]
    (w : Fin 3 → MvPolynomial (Fin 2) K) (i : Fin 2)
    (H : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    pderiv i (aeval (Sum.elim MvPolynomial.X w) H) =
      aeval (Sum.elim MvPolynomial.X w) (pderiv (Sum.inl i) H) +
        ∑ c : Fin 3, aeval (Sum.elim MvPolynomial.X w) (pderiv (Sum.inr c) H) * pderiv i (w c) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp]
    rcases k with j | c₀
    · have hp_inr : ∀ c : Fin 3,
          pderiv (Sum.inr c) (p * MvPolynomial.X (Sum.inl j)) =
            pderiv (Sum.inr c) p * MvPolynomial.X (Sum.inl j) := fun c ↦ by
        simp [pderiv_X]; ring
      simp_rw [hp_inr, pderiv_mul, aeval_X, Sum.elim_inl, pderiv_X, Pi.single_apply, map_add,
        map_mul]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, map_one, aeval_X, Sum.elim_inl, Fin.sum_univ_three]; ring
      · have hne : (Sum.inl j : Fin 2 ⊕ Fin 3) ≠ Sum.inl i := fun h ↦ hji (Sum.inl.inj h)
        simp only [hji, hne, ↓reduceIte, map_zero, aeval_X, Sum.elim_inl, Fin.sum_univ_three]; ring
    · have hp_inl : pderiv (Sum.inl i) (p * MvPolynomial.X (Sum.inr c₀)) =
          pderiv (Sum.inl i) p * MvPolynomial.X (Sum.inr c₀) := by
        simp [pderiv_X]; ring
      have hp_inr : ∀ c : Fin 3,
          aeval (Sum.elim MvPolynomial.X w)
            (pderiv (Sum.inr c) (p * MvPolynomial.X (Sum.inr c₀))) * pderiv i (w c) =
          aeval (Sum.elim MvPolynomial.X w) (pderiv (Sum.inr c) p) * w c₀ * pderiv i (w c) +
            if c = c₀ then aeval (Sum.elim MvPolynomial.X w) p * pderiv i (w c₀) else 0 :=
        fun c ↦ by
          rw [pderiv_mul, pderiv_X, Pi.single_apply]
          by_cases hcc : c = c₀
          · subst hcc
            simp only [↓reduceIte, map_add, map_mul, aeval_X, Sum.elim_inr, map_one]
            ring
          · have hne : (Sum.inr c₀ : Fin 2 ⊕ Fin 3) ≠ Sum.inr c := fun h ↦ hcc (Sum.inr.inj h).symm
            simp only [hne, hcc, ↓reduceIte, map_add, map_mul, aeval_X, Sum.elim_inr, map_zero]
            ring
      simp_rw [hp_inl, hp_inr, map_mul, aeval_X, Sum.elim_inr]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c₀]
      simp only [Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three]
      ring

private lemma aeval_sub_mem_pow_of_hasMinDeg_two {R K σ : Type*} [CommRing K] [CommRing R]
    [Algebra K R] [Finite σ] {𝔪 : Ideal R} {N : ℕ} (_hN : 1 ≤ N)
    {x₁ x₂ : σ → R} (hx₁ : ∀ k : σ, x₁ k ∈ 𝔪) (hx₂ : ∀ k : σ, x₂ k ∈ 𝔪)
    (hdiff : ∀ k : σ, x₂ k - x₁ k ∈ 𝔪 ^ N) :
    (∀ H : MvPolynomial σ K, aeval x₂ H - aeval x₁ H ∈ 𝔪 ^ N) ∧
    (∀ H : MvPolynomial σ K, HasMinDeg 2 H → aeval x₂ H - aeval x₁ H ∈ 𝔪 ^ (N + 1)) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have h1 : ∀ H : MvPolynomial σ K, aeval x₂ H - aeval x₁ H ∈ 𝔪 ^ N := fun H ↦ by
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      have heq : aeval x₂ (p + q) - aeval x₁ (p + q) =
          (aeval x₂ p - aeval x₁ p) + (aeval x₂ q - aeval x₁ q) := by simp; abel
      rw [heq]; exact (𝔪 ^ N).add_mem hp hq
    | mul_X p k hp =>
      have heq : aeval x₂ (p * MvPolynomial.X k) - aeval x₁ (p * MvPolynomial.X k) =
          (aeval x₂ p - aeval x₁ p) * x₂ k + aeval x₁ p * (x₂ k - x₁ k) := by simp; ring
      rw [heq]
      exact (𝔪 ^ N).add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hdiff k))
  refine ⟨h1, fun H hH ↦ ?_⟩
  have hpow_single : ∀ (k : σ) (e : ℕ), 2 ≤ e → x₂ k ^ e - x₁ k ^ e ∈ 𝔪 ^ (N + 1) := by
    intro k e he
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 2 := ⟨e - 2, by omega⟩
    clear he
    induction m with
    | zero =>
      have heq : x₂ k ^ 2 - x₁ k ^ 2 =
          (x₂ k - x₁ k) * x₂ k + (x₂ k - x₁ k) * x₁ k := by ring
      rw [heq, pow_succ]
      exact (𝔪 ^ N * 𝔪).add_mem (Ideal.mul_mem_mul (hdiff k) (hx₂ k))
        (Ideal.mul_mem_mul (hdiff k) (hx₁ k))
    | succ m ih =>
      have heq : x₂ k ^ (m + 3) - x₁ k ^ (m + 3) =
          (x₂ k ^ (m + 2) - x₁ k ^ (m + 2)) * x₂ k +
            x₁ k ^ (m + 2) * (x₂ k - x₁ k) := by ring
      rw [heq]
      refine (𝔪 ^ (N + 1)).add_mem (Ideal.mul_mem_right _ _ ih) ?_
      rw [pow_succ, mul_comm (𝔪 ^ N) 𝔪]
      exact Ideal.mul_mem_mul (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow (hx₁ k) _))
        (hdiff k)
  have hmonom : ∀ (s : σ →₀ ℕ) (u : Finset σ),
      (1 ≤ ∑ k ∈ u, s k → (∏ k ∈ u, x₁ k ^ s k) ∈ 𝔪 ∧ (∏ k ∈ u, x₂ k ^ s k) ∈ 𝔪) ∧
      ((∏ k ∈ u, x₂ k ^ s k) - (∏ k ∈ u, x₁ k ^ s k) ∈ 𝔪 ^ N) ∧
      (2 ≤ ∑ k ∈ u, s k → (∏ k ∈ u, x₂ k ^ s k) - (∏ k ∈ u, x₁ k ^ s k) ∈ 𝔪 ^ (N + 1)) := by
    intro s u
    induction u using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      obtain ⟨ih_mem, ih_N, ih_N1⟩ := ih
      have hmem_step : 1 ≤ ∑ k ∈ insert a t, s k →
          (∏ k ∈ insert a t, x₁ k ^ s k) ∈ 𝔪 ∧ (∏ k ∈ insert a t, x₂ k ^ s k) ∈ 𝔪 := by
        rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
        intro hsum1
        by_cases hsa : s a = 0
        · simp only [hsa, pow_zero, one_mul]
          exact ih_mem (by omega)
        · exact ⟨Ideal.mul_mem_right _ _ (Ideal.pow_le_self hsa (Ideal.pow_mem_pow (hx₁ a) _)),
            Ideal.mul_mem_right _ _ (Ideal.pow_le_self hsa (Ideal.pow_mem_pow (hx₂ a) _))⟩
      have hN_step : (∏ k ∈ insert a t, x₂ k ^ s k) - (∏ k ∈ insert a t, x₁ k ^ s k) ∈ 𝔪 ^ N := by
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        have hpa : x₂ a ^ s a - x₁ a ^ s a ∈ 𝔪 ^ N := by
          simpa using h1 (MvPolynomial.X a ^ s a)
        have heq : x₂ a ^ s a * (∏ k ∈ t, x₂ k ^ s k) - x₁ a ^ s a * (∏ k ∈ t, x₁ k ^ s k) =
            (x₂ a ^ s a - x₁ a ^ s a) * (∏ k ∈ t, x₂ k ^ s k) +
              x₁ a ^ s a * ((∏ k ∈ t, x₂ k ^ s k) - (∏ k ∈ t, x₁ k ^ s k)) := by ring
        rw [heq]
        exact (𝔪 ^ N).add_mem (Ideal.mul_mem_right _ _ hpa) (Ideal.mul_mem_left _ _ ih_N)
      refine ⟨hmem_step, hN_step, ?_⟩
      rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
      intro hsum2
      by_cases hsa0 : s a = 0
      · simp only [hsa0, pow_zero, one_mul]; exact ih_N1 (by omega)
      · by_cases hsa1 : s a = 1
        · rw [hsa1, pow_one, pow_one]
          have ht_pos : 1 ≤ ∑ k ∈ t, s k := by omega
          have heq : x₂ a * (∏ k ∈ t, x₂ k ^ s k) - x₁ a * (∏ k ∈ t, x₁ k ^ s k) =
              (x₂ a - x₁ a) * (∏ k ∈ t, x₂ k ^ s k) +
                x₁ a * ((∏ k ∈ t, x₂ k ^ s k) - (∏ k ∈ t, x₁ k ^ s k)) := by ring
          rw [heq, pow_succ]
          refine (𝔪 ^ N * 𝔪).add_mem (Ideal.mul_mem_mul (hdiff a) (ih_mem ht_pos).2) ?_
          rw [mul_comm (𝔪 ^ N) 𝔪]
          exact Ideal.mul_mem_mul (hx₁ a) ih_N
        · have hsa2 : 2 ≤ s a := by omega
          have heq : x₂ a ^ s a * (∏ k ∈ t, x₂ k ^ s k) - x₁ a ^ s a * (∏ k ∈ t, x₁ k ^ s k) =
              (x₂ a ^ s a - x₁ a ^ s a) * (∏ k ∈ t, x₂ k ^ s k) +
                x₁ a ^ s a * ((∏ k ∈ t, x₂ k ^ s k) - (∏ k ∈ t, x₁ k ^ s k)) := by ring
          rw [heq]
          refine (𝔪 ^ (N + 1)).add_mem (Ideal.mul_mem_right _ _ (hpow_single a (s a) hsa2)) ?_
          rw [pow_succ, mul_comm (𝔪 ^ N) 𝔪]
          exact Ideal.mul_mem_mul (Ideal.pow_le_self hsa0 (Ideal.pow_mem_pow (hx₁ a) _)) ih_N
  rw [H.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (𝔪 ^ (N + 1)).sum_mem fun s hs ↦ ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hdeg2 : 2 ≤ ∑ k : σ, s k := by
    have := hH s hs
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
  exact Ideal.mul_mem_left _ _ ((hmonom s Finset.univ).2.2 hdeg2)

/-- First-order jet congruence for Cramer tangent components:
$(\det J_w(f))(u, w^{(N)}) \cdot \partial_{u_i} w^{(N)}_c - \mathrm{cramerVec}_i(\mathrm{inr}\,c)
(u, w^{(N)})$ has minimal degree at least $N + 1$. -/
theorem hasMinDeg_cramerVec_jetW {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (N : ℕ) (i : Fin 2) (c : Fin 3) :
    let φN := aeval (Sum.elim MvPolynomial.X (jetW f N))
    HasMinDeg (N + 1)
      (φN (jacW f).det * pderiv i (jetW f N c) - φN (cramerVec f i (Sum.inr c))) := by
  intro φN
  have hfb : ∀ b : Fin 3, HasMinDeg (N + 1)
      (φN (pderiv (Sum.inl i) (f b)) +
        ∑ d : Fin 3, φN ((jacW f) b d) * pderiv i (jetW f N d)) := fun b ↦ by
    have hp := hasMinDeg_pderiv i (hasMinDeg_aeval_jetW_f hf N b)
    rwa [show N + 2 - 1 = N + 1 from rfl, pderiv_aeval_sum_elim] at hp
  have hcomb : φN (jacW f).det * pderiv i (jetW f N c) - φN (cramerVec f i (Sum.inr c)) =
      ∑ b : Fin 3, φN ((jacW f).adjugate c b) *
        (φN (pderiv (Sum.inl i) (f b)) +
          ∑ d : Fin 3, φN ((jacW f) b d) * pderiv i (jetW f N d)) := by
    have hadj_c := congrFun (congrFun (Matrix.adjugate_mul (jacW f)) c) c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hadj_c
    have hadj_off : ∀ d : Fin 3, d ≠ c →
        φN (∑ b : Fin 3, (jacW f).adjugate c b * (jacW f) b d) = 0 := fun d hdc ↦ by
      have h := congrFun (congrFun (Matrix.adjugate_mul (jacW f)) c) d
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hdc.symm, ↓reduceIte,
        smul_eq_mul, mul_zero] at h
      rw [h, map_zero]
    have hsum_d : ∑ b : Fin 3, φN ((jacW f).adjugate c b) *
        (∑ d : Fin 3, φN ((jacW f) b d) * pderiv i (jetW f N d)) =
        φN (jacW f).det * pderiv i (jetW f N c) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have hterm : ∀ d : Fin 3,
          (∑ b : Fin 3, φN ((jacW f).adjugate c b) * φN ((jacW f) b d) * pderiv i (jetW f N d)) =
            φN (∑ b : Fin 3, (jacW f).adjugate c b * (jacW f) b d) * pderiv i (jetW f N d) :=
        fun d ↦ by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [map_mul]
      simp_rw [hterm]
      rw [Finset.sum_eq_single c
        (fun d _ hdc ↦ by rw [hadj_off d hdc, zero_mul]) (by simp), hadj_c]
    have hsum_inl : ∑ b : Fin 3, φN ((jacW f).adjugate c b) * φN (pderiv (Sum.inl i) (f b)) =
        -φN (cramerVec f i (Sum.inr c)) := by
      rw [cramerVec_inr, map_neg, neg_neg, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ (map_mul _ _ _).symm
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hsum_inl, hsum_d]
    abel
  rw [hcomb]
  refine hasMinDeg_sum Finset.univ _ fun b _ ↦ ?_
  have h0_mul := hasMinDeg_mul (hasMinDeg_zero_left (φN ((jacW f).adjugate c b))) (hfb b)
  rwa [zero_add] at h0_mul

/-- First-order jet congruence for Cramer derivations on any $H \in K[u, w]$:
$(\det J_w(f))(u, w^{(N)}) \cdot \partial_{u_i}(H(u, w^{(N)})) - (D_i H)(u, w^{(N)})$ has minimal
degree at least $N + 1$. -/
theorem hasMinDeg_cramerDeriv_jetW {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (N : ℕ) (i : Fin 2) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    let φN := aeval (Sum.elim MvPolynomial.X (jetW f N))
    HasMinDeg (N + 1)
      (φN (jacW f).det * pderiv i (φN H) - φN (cramerDeriv f i H)) := by
  intro φN
  have heq : φN (jacW f).det * pderiv i (φN H) - φN (cramerDeriv f i H) =
      ∑ c : Fin 3, φN (pderiv (Sum.inr c) H) *
        (φN (jacW f).det * pderiv i (jetW f N c) - φN (cramerVec f i (Sum.inr c))) := by
    rw [show pderiv i (φN H) = _ from pderiv_aeval_sum_elim (jetW f N) i H,
      cramerDeriv, map_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [cramerVec_inl, map_mul, Fin.sum_univ_three]
    fin_cases i <;>
      simp only [↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one,
        one_ne_zero, map_zero, zero_mul, add_zero, zero_add] <;> ring
  rw [heq]
  refine hasMinDeg_sum Finset.univ _ fun c _ ↦ ?_
  have h0_mul := hasMinDeg_mul (hasMinDeg_zero_left (φN (pderiv (Sum.inr c) H)))
    (hasMinDeg_cramerVec_jetW hf N i c)
  rwa [zero_add] at h0_mul

/-- **Jet Vanishing Criterion**: $G \in I(X_{\mathrm{aff}})$ if and only if $G(u, w^{(N)}(u))$ has
minimal degree at least $N + 2$ for every $N \in \mathbb{N}$. -/
theorem mem_affIdeal_iff_forall_jetW {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (G : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    G ∈ affIdeal K X ↔
      ∀ N : ℕ, HasMinDeg (N + 2) (aeval (Sum.elim MvPolynomial.X (jetW f N)) G) := by
  classical
  constructor
  · intro hG N
    let φN : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval (Sum.elim MvPolynomial.X (jetW f N))
    have hev0_φN : ∀ H : MvPolynomial (Fin 2 ⊕ Fin 3) K, eval 0 (φN H) = eval 0 H := fun H ↦ by
      have hcomp := comp_aeval (Sum.elim MvPolynomial.X (jetW f N)) (aeval (0 : Fin 2 → K))
      have hfn := AlgHom.congr_fun hcomp H
      simp only [AlgHom.comp_apply, aeval_eq_eval] at hfn
      have h0_eq : (fun k : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
          (Sum.elim MvPolynomial.X (jetW f N) k)) = 0 := by
        ext (i | c)
        · simp
        · change eval 0 (jetW f N c) = 0
          exact (hasMinDeg_one_iff_eval_zero _).mp
            (hasMinDeg_mono (by decide) (hasMinDeg_jetW_two hf N c))
      rwa [h0_eq] at hfn
    have hstep : ∀ m : ℕ, m ≤ N + 2 → ∀ H ∈ affIdeal K X, HasMinDeg m (φN H) := by
      intro m
      induction m with
      | zero => exact fun _ _ _ ↦ hasMinDeg_zero_left _
      | succ m ih =>
        intro hm_le H hH
        have hm_le_N1 : m ≤ N + 1 := by omega
        have hev0_H : eval 0 (φN H) = 0 := by
          rw [hev0_φN]
          simpa [aeval_eq_eval] using
            MvPolynomial.mem_vanishingIdeal_iff.mp hH 0 (zero_mem_affChart hX)
        refine hasMinDeg_succ_of_pderiv hev0_H fun i ↦ ?_
        have hD_mem : cramerDeriv f i H ∈ affIdeal K X := cramerDeriv_mem_affIdeal hX hf i hH
        have hD_deg : HasMinDeg m (φN (cramerDeriv f i H)) := ih (by omega) _ hD_mem
        have hdiff_deg : HasMinDeg m
            (φN (jacW f).det * pderiv i (φN H) - φN (cramerDeriv f i H)) :=
          hasMinDeg_mono hm_le_N1 (hasMinDeg_cramerDeriv_jetW hf N i H)
        have hprod_deg : HasMinDeg m (φN (jacW f).det * pderiv i (φN H)) := by
          have heq := sub_add_cancel (φN (jacW f).det * pderiv i (φN H)) (φN (cramerDeriv f i H))
          rw [← heq]; exact hasMinDeg_add hdiff_deg hD_deg
        have hu0 : eval 0 (φN (jacW f).det) ≠ 0 := by
          rw [hev0_φN, eval_zero_jacW_det hf]; exact one_ne_zero
        exact hasMinDeg_of_eval_zero_ne_zero_mul hu0 hprod_deg
    exact hstep (N + 2) le_rfl G hG
  · intro hall
    let I_aff := affIdeal K X
    have : I_aff.IsPrime := isPrime_affIdeal hX
    let R := MvPolynomial (Fin 2 ⊕ Fin 3) K ⧸ I_aff
    let mkR : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] R := Ideal.Quotient.mkₐ K I_aff
    let 𝔪 : Ideal R := Ideal.map mkR.toRingHom (Ideal.span (Set.range MvPolynomial.X))
    have h𝔪_ne_top : 𝔪 ≠ ⊤ := fun htop ↦ by
      have hker_le : ∀ g ∈ I_aff, eval (0 : Fin 2 ⊕ Fin 3 → K) g = 0 := fun g hg ↦ by
        simpa [aeval_eq_eval] using
          MvPolynomial.mem_vanishingIdeal_iff.mp hg 0 (zero_mem_affChart hX)
      let ev0R : R →+* K := Ideal.Quotient.lift I_aff (eval 0) hker_le
      have h𝔪_ker : 𝔪 ≤ RingHom.ker ev0R := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change ev0R (Ideal.Quotient.mk I_aff (MvPolynomial.X k)) = 0
        dsimp only [ev0R]
        rw [Ideal.Quotient.lift_mk]
        simp
      have h1 : ev0R 1 = 0 := h𝔪_ker (htop.symm ▸ Submodule.mem_top)
      rw [map_one] at h1
      exact one_ne_zero h1
    let ιU : MvPolynomial (Fin 2) K →ₐ[K] R :=
      mkR.comp (aeval fun i : Fin 2 ↦ MvPolynomial.X (Sum.inl i))
    have hX_mem_𝔪 : ∀ k : Fin 2 ⊕ Fin 3, mkR (MvPolynomial.X k) ∈ 𝔪 := fun k ↦
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, rfl⟩)
    have hιU_minDeg : ∀ {m : ℕ} {P : MvPolynomial (Fin 2) K},
        HasMinDeg m P → ιU P ∈ 𝔪 ^ m := by
      intro m P hP
      rw [P.as_sum, map_sum]
      refine (𝔪 ^ m).sum_mem fun s hs ↦ ?_
      have hge : m ≤ ∑ i : Fin 2, s i := by
        have := hP s hs; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
      have hm_mon : monomial s (P.coeff s) = C (P.coeff s) * ∏ i : Fin 2, MvPolynomial.X i ^ s i :=
        by rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [hm_mon, map_mul, map_prod]
      have hprod_mem : (∏ i : Fin 2, ιU (MvPolynomial.X i ^ s i)) ∈ 𝔪 ^ (∑ i : Fin 2, s i) := by
        have hstep : ∀ u : Finset (Fin 2),
            (∏ i ∈ u, ιU (MvPolynomial.X i ^ s i)) ∈ 𝔪 ^ (∑ i ∈ u, s i) := by
          intro u
          induction u using Finset.induction_on with
          | empty => simp
          | insert i t hit ih =>
            rw [Finset.prod_insert hit, Finset.sum_insert hit, pow_add 𝔪, map_pow]
            exact Ideal.mul_mem_mul
              (Ideal.pow_mem_pow (by simpa [ιU] using hX_mem_𝔪 (Sum.inl i)) (s i)) ih
        exact hstep Finset.univ
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge hprod_mem)
    have haev0_gen : ∀ P : MvPolynomial (Fin 2 ⊕ Fin 3) K,
        aeval (0 : Fin 2 ⊕ Fin 3 → R) P = algebraMap K R (eval 0 P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m _ => simp only [map_mul, aeval_X, Pi.zero_apply, mul_zero, eval_X, map_zero]
    have hw_cong : ∀ (k : ℕ) (b : Fin 3),
        mkR (MvPolynomial.X (Sum.inr b)) - ιU (jetW f k b) ∈ 𝔪 ^ (k + 2) := by
      intro k
      induction k with
      | zero =>
        intro b
        simp only [jetW_zero, Pi.zero_apply, map_zero, sub_zero, zero_add]
        let rb := f b - MvPolynomial.X (Sum.inr b)
        have hfb_R : mkR (f b) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hf.1 b)
        have h0_rb : eval 0 rb = 0 := (hasMinDeg_one_iff_eval_zero rb).mp
          (hasMinDeg_mono (by decide) (hasMinDeg_two_sub_X_inr hf b))
        have hrb_eq : mkR (MvPolynomial.X (Sum.inr b)) =
            -(aeval (fun m ↦ mkR (MvPolynomial.X m)) rb - aeval (0 : Fin 2 ⊕ Fin 3 → R) rb) := by
          rw [haev0_gen rb, h0_rb, map_zero, sub_zero,
            show aeval (fun m ↦ mkR (MvPolynomial.X m)) rb = mkR rb from
              AlgHom.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by simp) rb]
          simp only [rb, map_sub, hfb_R, zero_sub, neg_neg]
        rw [hrb_eq]
        exact (𝔪 ^ 2).neg_mem ((aeval_sub_mem_pow_of_hasMinDeg_two (by decide : 1 ≤ 1)
          (fun _ ↦ (𝔪).zero_mem) hX_mem_𝔪 (fun m ↦ by simpa using hX_mem_𝔪 m)).2 rb
          (hasMinDeg_two_sub_X_inr hf b))
      | succ k ih =>
        intro b
        let x₁ : Fin 2 ⊕ Fin 3 → R :=
          Sum.elim (fun i ↦ mkR (MvPolynomial.X (Sum.inl i))) (fun c ↦ ιU (jetW f k c))
        let x₂ : Fin 2 ⊕ Fin 3 → R := fun m ↦ mkR (MvPolynomial.X m)
        have hx₁_𝔪 : ∀ m : Fin 2 ⊕ Fin 3, x₁ m ∈ 𝔪 := by
          rintro (i | c)
          · exact hX_mem_𝔪 (Sum.inl i)
          · exact Ideal.pow_le_self (by decide)
              (hιU_minDeg (hasMinDeg_jetW_two hf k c))
        have hdiff_k : ∀ m : Fin 2 ⊕ Fin 3, x₂ m - x₁ m ∈ 𝔪 ^ (k + 2) := by
          rintro (i | c)
          · simp [x₁, x₂]
          · exact ih c
        let rb := f b - MvPolynomial.X (Sum.inr b)
        have hfb_R : mkR (f b) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hf.1 b)
        have haev₂ : aeval x₂ rb = -mkR (MvPolynomial.X (Sum.inr b)) := by
          have heq : aeval x₂ rb = mkR rb :=
            AlgHom.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by simp [x₂]) rb
          rw [heq]; simp [rb, hfb_R]
        have haev₁ : aeval x₁ rb = -ιU (jetW f (k + 1) b) := by
          have hcomp : (aeval x₁ : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] R) =
              ιU.comp (aeval (Sum.elim MvPolynomial.X (jetW f k))) :=
            MvPolynomial.algHom_ext fun m ↦ by rcases m with i | c <;> simp [x₁, ιU]
          have hstep : jetW f (k + 1) b =
              -aeval (Sum.elim MvPolynomial.X (jetW f k)) rb := by
            simp only [jetW_succ, rb, map_sub, aeval_X, Sum.elim_inr]; ring
          rw [AlgHom.congr_fun hcomp rb, AlgHom.comp_apply, hstep, map_neg, neg_neg]
        have hsub_eq : mkR (MvPolynomial.X (Sum.inr b)) - ιU (jetW f (k + 1) b) =
            -(aeval x₂ rb - aeval x₁ rb) := by
          rw [haev₂, haev₁]; ring
        rw [hsub_eq]
        exact (𝔪 ^ (k + 3)).neg_mem ((aeval_sub_mem_pow_of_hasMinDeg_two (by omega)
          hx₁_𝔪 hX_mem_𝔪 hdiff_k).2 rb (hasMinDeg_two_sub_X_inr hf b))
    have hG_mem_all : ∀ n : ℕ, mkR G ∈ 𝔪 ^ n := fun n ↦ by
      let x₁ : Fin 2 ⊕ Fin 3 → R :=
        Sum.elim (fun i ↦ mkR (MvPolynomial.X (Sum.inl i))) (fun c ↦ ιU (jetW f n c))
      let x₂ : Fin 2 ⊕ Fin 3 → R := fun m ↦ mkR (MvPolynomial.X m)
      have hx₁_𝔪 : ∀ m : Fin 2 ⊕ Fin 3, x₁ m ∈ 𝔪 := by
        rintro (i | c)
        · exact hX_mem_𝔪 (Sum.inl i)
        · exact Ideal.pow_le_self (by decide) (hasMinDeg_jetW_two hf n c |> hιU_minDeg)
      have hdiff_n : ∀ m : Fin 2 ⊕ Fin 3, x₂ m - x₁ m ∈ 𝔪 ^ (n + 2) := by
        rintro (i | c)
        · simp [x₁, x₂]
        · exact hw_cong n c
      have haev₂ : aeval x₂ G = mkR G :=
        AlgHom.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by simp [x₂]) G
      have haev₁ : aeval x₁ G = ιU (aeval (Sum.elim MvPolynomial.X (jetW f n)) G) := by
        have hcomp : (aeval x₁ : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] R) =
            ιU.comp (aeval (Sum.elim MvPolynomial.X (jetW f n))) :=
          MvPolynomial.algHom_ext fun m ↦ by rcases m with i | c <;> simp [x₁, ιU]
        exact AlgHom.congr_fun hcomp G
      have hsub_mem : mkR G - ιU (aeval (Sum.elim MvPolynomial.X (jetW f n)) G) ∈ 𝔪 ^ (n + 2) := by
        rw [← haev₂, ← haev₁]
        exact (aeval_sub_mem_pow_of_hasMinDeg_two (by omega) hx₁_𝔪 hX_mem_𝔪 hdiff_n).1 G
      have hjet_mem : ιU (aeval (Sum.elim MvPolynomial.X (jetW f n)) G) ∈ 𝔪 ^ (n + 2) :=
        hιU_minDeg (hall n)
      have hsum_mem : mkR G ∈ 𝔪 ^ (n + 2) := by
        rw [← sub_add_cancel (mkR G) (ιU (aeval (Sum.elim MvPolynomial.X (jetW f n)) G))]
        exact (𝔪 ^ (n + 2)).add_mem hsub_mem hjet_mem
      exact Ideal.pow_le_pow_right (by omega) hsum_mem
    have hbot : mkR G ∈ (⨅ n : ℕ, 𝔪 ^ n) := Ideal.mem_iInf.mpr hG_mem_all
    rw [Ideal.iInf_pow_eq_bot_of_isDomain 𝔪 h𝔪_ne_top, Submodule.mem_bot] at hbot
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hbot

end ImplicitFrameAndJets

end PaperLib.AlgebraicGeometry.ProjectiveSpace
