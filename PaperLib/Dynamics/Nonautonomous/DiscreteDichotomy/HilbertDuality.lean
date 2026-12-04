module

public import PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences

/-!
# Hilbert-Space Adjoint Duality, Range-Sharing Projections, and Weak Extraction

Adjoint duality and weak compactness results for integer-indexed discrete exponential dichotomies
on Hilbert and normed spaces:
1. Adjoints of bounded idempotents on Hilbert spaces: idempotence preservation, kernel-range
   orthogonality `ker P* = (ran P)ᗮ`, and kernel rank equality `rank (ker P*) = rank (ker P)`.
2. Time-reversed adjoint duality on `{ℤ⁺, ℤ⁻, ℤ}` relating `(A(n), P(n))` to
   `(A(-n - 1)*, P(-n)*)` with identical constants `(K, α)`.
3. Inverse-adjoint duality on order-connected subsets `J ⊆ ℤ` with invertible steps, relating
   `(A(n), P(n))` to `((A(n)⁻¹)*, Id - P(n)*)` with identical constants `(K, α)`.
4. Stability of exponential dichotomies on `ℤ⁺` under replacing `P(n)` by the conjugated
   projection family `Φ_A(n, 0) P₀ Φ_A(0, n)` for any idempotent `P₀` sharing `ran P(0)`.
5. Cantor weak diagonal extraction for uniformly bounded families `ℕ → ℤ → H` in a Hilbert space.

## Main declarations

- `PaperLib.Dynamics.isIdempotentElem_adjoint`,
  `PaperLib.Dynamics.ker_adjoint_eq_orthogonal_range`,
  `PaperLib.Dynamics.rank_ker_adjoint_eq`.
- `PaperLib.Dynamics.hasIntExpDichotomyWith_timeRevAdjoint_iff`,
  `PaperLib.Dynamics.hasIntExpDichotomyRel_timeRevAdjoint_iff`,
  `PaperLib.Dynamics.hasIntExpDichotomy_timeRevAdjoint_iff`.
- `PaperLib.Dynamics.hasIntExpDichotomyWith_invAdjoint_iff`,
  `PaperLib.Dynamics.hasIntExpDichotomyRel_invAdjoint_iff`,
  `PaperLib.Dynamics.hasIntExpDichotomy_invAdjoint_iff`.
- `PaperLib.Dynamics.HasIntExpDichotomyWith.conjRangeSharing_Ici_zero`,
  `PaperLib.Dynamics.HasIntExpDichotomyRel.conjRangeSharing_Ici_zero`.
- `PaperLib.Dynamics.exists_subseq_tendsto_inner_int`.
-/

public section

open Filter Topology

namespace PaperLib.Dynamics

section GeneralCLMHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private lemma isIdempotentElem_clm_iff {P : X →L[𝕜] X} :
    IsIdempotentElem P ↔ P.comp P = P := Iff.rfl

private lemma comp_self_of_isIdempotentElem {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    P.comp P = P := hP

private lemma isIdempotentElem_id_sub {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    IsIdempotentElem (ContinuousLinearMap.id 𝕜 X - P) := by
  rw [isIdempotentElem_clm_iff] at hP ⊢
  ext x
  have h1 : P (P x) = P x := DFunLike.congr_fun hP x
  simp [sub_apply, h1]

private lemma clmInv_id :
    clmInv (ContinuousLinearMap.id 𝕜 X) = ContinuousLinearMap.id 𝕜 X := by
  have hid : IsUnit (ContinuousLinearMap.id 𝕜 X) := isUnit_one
  simpa [ContinuousLinearMap.comp_id] using clmInv_comp_of_isUnit hid

private lemma clmInv_comp_eq_of_isUnit {S T : X →L[𝕜] X} (hS : IsUnit S) (hT : IsUnit T) :
    clmInv (S.comp T) = (clmInv T).comp (clmInv S) := by
  have hST : IsUnit (S.comp T) := hS.mul hT
  calc clmInv (S.comp T)
      = (clmInv (S.comp T)).comp (ContinuousLinearMap.id 𝕜 X) := by
          rw [ContinuousLinearMap.comp_id]
    _ = (clmInv (S.comp T)).comp ((S.comp T).comp ((clmInv T).comp (clmInv S))) := by
          rw [ContinuousLinearMap.comp_assoc S T,
            ← ContinuousLinearMap.comp_assoc T (clmInv T) (clmInv S),
            comp_clmInv_of_isUnit hT, ContinuousLinearMap.id_comp, comp_clmInv_of_isUnit hS]
    _ = ((clmInv (S.comp T)).comp (S.comp T)).comp ((clmInv T).comp (clmInv S)) := by
          rw [← ContinuousLinearMap.comp_assoc]
    _ = (clmInv T).comp (clmInv S) := by
          rw [clmInv_comp_of_isUnit hST, ContinuousLinearMap.id_comp]

private lemma clmInv_comm_of_isUnit {T P Q : X →L[𝕜] X} (hT : IsUnit T)
    (hcomm : T.comp P = Q.comp T) : P.comp (clmInv T) = (clmInv T).comp Q := by
  calc P.comp (clmInv T)
      = ((clmInv T).comp T).comp (P.comp (clmInv T)) := by
          rw [clmInv_comp_of_isUnit hT, ContinuousLinearMap.id_comp]
    _ = (clmInv T).comp ((T.comp P).comp (clmInv T)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (clmInv T).comp ((Q.comp T).comp (clmInv T)) := by rw [hcomm]
    _ = (clmInv T).comp Q := by
          rw [ContinuousLinearMap.comp_assoc Q T (clmInv T), comp_clmInv_of_isUnit hT,
            ContinuousLinearMap.comp_id]

end GeneralCLMHelpers

/-! ### 1. Adjoints of bounded idempotents on Hilbert spaces -/

section AdjointIdempotent

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma isUnit_adjoint {T : H →L[𝕜] H} (hT : IsUnit T) :
    IsUnit (ContinuousLinearMap.adjoint T) := by
  refine ⟨⟨ContinuousLinearMap.adjoint T, ContinuousLinearMap.adjoint (clmInv T), ?_, ?_⟩, rfl⟩
  · change (ContinuousLinearMap.adjoint T).comp (ContinuousLinearMap.adjoint (clmInv T)) =
      ContinuousLinearMap.id 𝕜 H
    rw [← ContinuousLinearMap.adjoint_comp, clmInv_comp_of_isUnit hT,
      ContinuousLinearMap.adjoint_id]
  · change (ContinuousLinearMap.adjoint (clmInv T)).comp (ContinuousLinearMap.adjoint T) =
      ContinuousLinearMap.id 𝕜 H
    rw [← ContinuousLinearMap.adjoint_comp, comp_clmInv_of_isUnit hT,
      ContinuousLinearMap.adjoint_id]

private lemma clmInv_adjoint_of_isUnit {T : H →L[𝕜] H} (hT : IsUnit T) :
    clmInv (ContinuousLinearMap.adjoint T) = ContinuousLinearMap.adjoint (clmInv T) := by
  have hadj : IsUnit (ContinuousLinearMap.adjoint T) := isUnit_adjoint hT
  calc clmInv (ContinuousLinearMap.adjoint T)
      = (clmInv (ContinuousLinearMap.adjoint T)).comp (ContinuousLinearMap.id 𝕜 H) := by
          rw [ContinuousLinearMap.comp_id]
    _ = (clmInv (ContinuousLinearMap.adjoint T)).comp
          ((ContinuousLinearMap.adjoint T).comp (ContinuousLinearMap.adjoint (clmInv T))) := by
          rw [← ContinuousLinearMap.adjoint_comp, clmInv_comp_of_isUnit hT,
            ContinuousLinearMap.adjoint_id]
    _ = ((clmInv (ContinuousLinearMap.adjoint T)).comp (ContinuousLinearMap.adjoint T)).comp
          (ContinuousLinearMap.adjoint (clmInv T)) := by
          rw [← ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.adjoint (clmInv T) := by
          rw [clmInv_comp_of_isUnit hadj, ContinuousLinearMap.id_comp]

/-- The Hilbert-space adjoint of a bounded idempotent operator is idempotent. -/
theorem isIdempotentElem_adjoint {P : H →L[𝕜] H} (hP : IsIdempotentElem P) :
    IsIdempotentElem (ContinuousLinearMap.adjoint P) := by
  rw [isIdempotentElem_clm_iff] at hP ⊢
  rw [← ContinuousLinearMap.adjoint_comp, hP]

/-- The kernel of `ContinuousLinearMap.adjoint P` equals the orthogonal complement
`(range P)ᗮ`. -/
theorem ker_adjoint_eq_orthogonal_range (P : H →L[𝕜] H) :
    LinearMap.ker ((ContinuousLinearMap.adjoint P : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      (LinearMap.range (P : H →ₗ[𝕜] H))ᗮ := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    rcases hu with ⟨y, rfl⟩
    change inner 𝕜 (P y) x = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_right]
  · intro hx
    change ContinuousLinearMap.adjoint P x = 0
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact inner_eq_zero_symm.mp (hx (P y) ⟨y, rfl⟩)

/-- For a bounded idempotent `P` on a Hilbert space `H`, `ker (adjoint P)` and `ker P` have
equal cardinal vector-space rank. -/
theorem rank_ker_adjoint_eq {P : H →L[𝕜] H} (hP : IsIdempotentElem P) :
    Module.rank 𝕜 (LinearMap.ker ((ContinuousLinearMap.adjoint P : H →L[𝕜] H) : H →ₗ[𝕜] H)) =
      Module.rank 𝕜 (LinearMap.ker (P : H →ₗ[𝕜] H)) := by
  let R := LinearMap.range (P : H →ₗ[𝕜] H)
  let K₁ := LinearMap.ker (P : H →ₗ[𝕜] H)
  let K₂ := LinearMap.ker ((ContinuousLinearMap.adjoint P : H →L[𝕜] H) : H →ₗ[𝕜] H)
  have hR_eq : R = LinearMap.ker ((ContinuousLinearMap.id 𝕜 H - P : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
    ext y
    simp only [R, LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      exact (DFunLike.congr_fun hP.eq x).symm
    · intro hy
      exact ⟨y, hy.symm⟩
  have hR_closed : IsClosed (R : Set H) := by
    rw [hR_eq]
    exact (ContinuousLinearMap.id 𝕜 H - P).isClosed_ker
  have := hR_closed.completeSpace_coe
  have hcompl_orth : IsCompl R Rᗮ := R.isCompl_orthogonal
  have hcompl_ker : IsCompl R K₁ := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y ⟨hyR, hyK⟩ ↦ ?_),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    · rcases hyR with ⟨x, rfl⟩
      change P (P x) = 0 at hyK
      have h1 : P (P x) = P x := DFunLike.congr_fun hP.eq x
      exact h1.symm.trans hyK
    · rw [Submodule.mem_sup]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker]
      change P (x - P x) = 0
      have h1 : P (P x) = P x := DFunLike.congr_fun hP.eq x
      rw [map_sub, h1, sub_self]
  let e : K₂ ≃ₗ[𝕜] K₁ :=
    (LinearEquiv.ofEq K₂ Rᗮ (ker_adjoint_eq_orthogonal_range P)).trans
      ((Submodule.quotientEquivOfIsCompl R Rᗮ hcompl_orth).symm.trans
        (Submodule.quotientEquivOfIsCompl R K₁ hcompl_ker))
  exact e.rank_eq

end AdjointIdempotent

/-! ### 2. Time-reversed adjoint dichotomy duality -/

section TimeRevAdjoint

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private def timeRevPair (J J' : Set ℤ) : Prop :=
  (J = Set.Ici 0 ∧ J' = Set.Iic 0) ∨ (J = Set.Iic 0 ∧ J' = Set.Ici 0) ∨
    (J = Set.univ ∧ J' = Set.univ)

private lemma timeRevPair_symm {J J' : Set ℤ} (h : timeRevPair J J') : timeRevPair J' J := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma timeRevPair_ordConnected_left {J J' : Set ℤ} (h : timeRevPair J J') :
    J.OrdConnected := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Set.ordConnected_Ici
  · exact Set.ordConnected_Iic
  · exact Set.ordConnected_univ

private lemma timeRevPair_neg_mem_iff {J J' : Set ℤ} (h : timeRevPair J J') (n : ℤ) :
    n ∈ J' ↔ -n ∈ J := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma timeRevPair_stepDomain_iff {J J' : Set ℤ} (h : timeRevPair J J') (n : ℤ) :
    n ∈ stepDomain J' ↔ -n - 1 ∈ stepDomain J := by
  rw [mem_stepDomain_iff, mem_stepDomain_iff, timeRevPair_neg_mem_iff h n,
    timeRevPair_neg_mem_iff h (n + 1)]
  have h1 : -(n + 1) = -n - 1 := by ring
  have h2 : -n - 1 + 1 = -n := by ring
  rw [h1, h2, and_comm]

private lemma intEvolAux_timeRevAdjoint (A : ℤ → H →L[𝕜] H) (n : ℤ) :
    ∀ d : ℕ,
      intEvolAux (fun k ↦ ContinuousLinearMap.adjoint (A (-k - 1))) n d =
        ContinuousLinearMap.adjoint (intEvol A (-n) (-(n + d)))
  | 0 => by simp [ContinuousLinearMap.adjoint_id]
  | d + 1 => by
      have hcast : -(n + ((d + 1 : ℕ) : ℤ)) = -(n + (d : ℤ)) - 1 := by push_cast; ring
      have hstep : -(n + (d : ℤ)) - 1 + 1 ≤ -n := by omega
      have hev :
          (intEvol A (-n) (-(n + (d : ℤ)))).comp (A (-(n + (d : ℤ)) - 1)) =
            intEvol A (-n) (-(n + (d : ℤ)) - 1) := by
        have h := intEvol_add_one_right A hstep
        rwa [show -(n + (d : ℤ)) - 1 + 1 = -(n + (d : ℤ)) by ring] at h
      rw [intEvolAux_succ, intEvolAux_timeRevAdjoint A n d, ← ContinuousLinearMap.adjoint_comp,
        hcast, hev]

private lemma intEvol_timeRevAdjoint (A : ℤ → H →L[𝕜] H) (m n : ℤ) :
    intEvol (fun k ↦ ContinuousLinearMap.adjoint (A (-k - 1))) m n =
      ContinuousLinearMap.adjoint (intEvol A (-n) (-m)) := by
  rw [intEvol_def, intEvolAux_timeRevAdjoint]
  rcases le_total n m with hnm | hmn
  · have hm : -(n + ((m - n).toNat : ℤ)) = -m := by omega
    rw [hm]
  · have hm : -(n + ((m - n).toNat : ℤ)) = -n := by omega
    rw [hm, intEvol_self, intEvol_of_le_self A (by omega)]

private lemma timeRevAdjoint_kerIso_and_back {A P : ℤ → H →L[𝕜] H} {m n : ℤ}
    (hmn : m ≤ n) (hPa : IsIdempotentElem (P (-n))) (hPb : IsIdempotentElem (P (-m)))
    (hcomm : (intEvol A (-m) (-n)).comp (P (-n)) = (P (-m)).comp (intEvol A (-m) (-n)))
    (hiso : IsIntKerIso (intEvol A (-m) (-n)) (P (-n)) (P (-m))) :
    IsIntKerIso (intEvol (fun k ↦ ContinuousLinearMap.adjoint (A (-k - 1))) n m)
        (ContinuousLinearMap.adjoint (P (-m))) (ContinuousLinearMap.adjoint (P (-n))) ∧
      intEvolBack (fun k ↦ ContinuousLinearMap.adjoint (A (-k - 1)))
        (fun k ↦ ContinuousLinearMap.adjoint (P (-k))) m n =
        ContinuousLinearMap.adjoint (intEvolBack A P (-n) (-m)) := by
  let B := fun k ↦ ContinuousLinearMap.adjoint (A (-k - 1))
  let Ptilde := fun k ↦ ContinuousLinearMap.adjoint (P (-k))
  let U := intEvolBack A P (-n) (-m)
  let V := ContinuousLinearMap.adjoint U
  have hab : -n ≤ -m := by omega
  have hev : intEvol B n m = ContinuousLinearMap.adjoint (intEvol A (-m) (-n)) :=
    intEvol_timeRevAdjoint A n m
  have hcomm' : (intEvol B n m).comp (Ptilde m) = (Ptilde n).comp (intEvol B n m) := by
    dsimp only [Ptilde]
    rw [hev, ← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp, hcomm]
  have h1 : V.comp (intEvol B n m) = ContinuousLinearMap.id 𝕜 H - Ptilde m := by
    have hcomp := congrArg ContinuousLinearMap.adjoint (intEvol_comp_intEvolBack hab hPb hiso)
    rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_id] at hcomp
    simpa only [V, U, hev, Ptilde] using hcomp
  have h2 :
      ((ContinuousLinearMap.id 𝕜 H - Ptilde n).comp (intEvol B n m)).comp V =
        ContinuousLinearMap.id 𝕜 H - Ptilde n := by
    have hcomp := congrArg ContinuousLinearMap.adjoint
      (intEvolBack_comp_intEvol_sub_proj hab hPa hPb hiso)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, map_sub,
      ContinuousLinearMap.adjoint_id] at hcomp
    simpa only [V, U, hev, Ptilde] using hcomp
  have h3 : V.comp (Ptilde n) = 0 := by
    have hcomp := congrArg ContinuousLinearMap.adjoint (proj_comp_intEvolBack hab hPb hiso)
    rw [ContinuousLinearMap.adjoint_comp, map_zero] at hcomp
    simpa only [V, U, hev, Ptilde] using hcomp
  have h4 : (Ptilde m).comp V = 0 := by
    have hcomp := congrArg ContinuousLinearMap.adjoint (intEvolBack_comp_proj hab hPb hiso)
    rw [ContinuousLinearMap.adjoint_comp, map_zero] at hcomp
    simpa only [V, U, hev, Ptilde] using hcomp
  let Km := LinearMap.ker ((Ptilde m : H →L[𝕜] H) : H →ₗ[𝕜] H)
  let Kn := LinearMap.ker ((Ptilde n : H →L[𝕜] H) : H →ₗ[𝕜] H)
  let fwd : Km →L[𝕜] Kn :=
    ((intEvol B n m).comp Km.subtypeL).codRestrict Kn fun w ↦ by
      rw [LinearMap.mem_ker]
      change Ptilde n (intEvol B n m w) = 0
      have hc := DFunLike.congr_fun hcomm' (w : H)
      change intEvol B n m (Ptilde m w) = Ptilde n (intEvol B n m w) at hc
      have hw : Ptilde m w = 0 := LinearMap.mem_ker.mp w.2
      rw [← hc, hw, map_zero]
  let bwd : Kn →L[𝕜] Km :=
    (V.comp Kn.subtypeL).codRestrict Km fun z ↦ by
      rw [LinearMap.mem_ker]
      exact DFunLike.congr_fun h4 (z : H)
  have hiso' : IsIntKerIso (intEvol B n m) (Ptilde m) (Ptilde n) := by
    refine ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd (fun w ↦ Subtype.ext ?_)
      (fun z ↦ Subtype.ext ?_), fun _ ↦ rfl⟩
    · change V (intEvol B n m w) = w
      have hc := DFunLike.congr_fun h1 (w : H)
      have hw : Ptilde m w = 0 := LinearMap.mem_ker.mp w.2
      simpa [hw] using hc
    · change intEvol B n m (V z) = z
      have hc := DFunLike.congr_fun h2 (z : H)
      have hz : Ptilde n z = 0 := LinearMap.mem_ker.mp z.2
      have hVz : Ptilde m (V z) = 0 := DFunLike.congr_fun h4 (z : H)
      have hEVz : Ptilde n (intEvol B n m (V z)) = 0 := by
        have hcc := DFunLike.congr_fun hcomm' (V z)
        change intEvol B n m (Ptilde m (V z)) = Ptilde n (intEvol B n m (V z)) at hcc
        rw [← hcc, hVz, map_zero]
      simpa [hz, hEVz] using hc
  refine ⟨hiso', ?_⟩
  symm
  refine eq_intEvolBack_of_comp hmn (isIdempotentElem_adjoint hPa) hiso'
    (fun x ↦ LinearMap.mem_ker.mpr (DFunLike.congr_fun h4 x)) ?_
  ext x
  have hVsub : V x = V ((ContinuousLinearMap.id 𝕜 H - Ptilde n) x) := by
    have h3x := DFunLike.congr_fun h3 x
    change V (Ptilde n x) = 0 at h3x
    simp [map_sub, h3x]
  have hc := DFunLike.congr_fun h2 ((ContinuousLinearMap.id 𝕜 H - Ptilde n) x)
  have hsub_id :
      (ContinuousLinearMap.id 𝕜 H - Ptilde n) ((ContinuousLinearMap.id 𝕜 H - Ptilde n) x) =
        (ContinuousLinearMap.id 𝕜 H - Ptilde n) x :=
    DFunLike.congr_fun (isIdempotentElem_id_sub (isIdempotentElem_adjoint hPa)).eq x
  have hV_ker : Ptilde m (V ((ContinuousLinearMap.id 𝕜 H - Ptilde n) x)) = 0 :=
    DFunLike.congr_fun h4 _
  have hEV_ker :
      Ptilde n (intEvol B n m (V ((ContinuousLinearMap.id 𝕜 H - Ptilde n) x))) = 0 := by
    have hcc := DFunLike.congr_fun hcomm' (V ((ContinuousLinearMap.id 𝕜 H - Ptilde n) x))
    change intEvol B n m (Ptilde m _) = Ptilde n (intEvol B n m _) at hcc
    rw [← hcc, hV_ker, map_zero]
  change intEvol B n m (V x) = (ContinuousLinearMap.id 𝕜 H - Ptilde n) x
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hsub_id] at hc
  conv_lhs at hc => rw [sub_apply, ContinuousLinearMap.id_apply]
  rw [hEV_ker, sub_zero] at hc
  rw [hVsub]
  exact hc

private lemma hasIntExpDichotomyWith_timeRevAdjoint_mp {J J' : Set ℤ} (hJJ' : timeRevPair J J')
    {A P : ℤ → H →L[𝕜] H} {K α : ℝ} (hd : HasIntExpDichotomyWith J A P K α) :
    HasIntExpDichotomyWith J' (fun n ↦ ContinuousLinearMap.adjoint (A (-n - 1)))
      (fun n ↦ ContinuousLinearMap.adjoint (P (-n))) K α := by
  have hJ : J.OrdConnected := timeRevPair_ordConnected_left hJJ'
  refine ⟨hd.pos_K, hd.pos_α, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact isIdempotentElem_adjoint (hd.idempotent ((timeRevPair_neg_mem_iff hJJ' n).mp hn))
  · intro n hn
    have hk : -n - 1 ∈ stepDomain J := (timeRevPair_stepDomain_iff hJJ' n).mp hn
    have hk1 : -n - 1 + 1 = -n := by ring
    refine ⟨?_, ?_⟩
    · have hcomm := congrArg ContinuousLinearMap.adjoint (hd.comm_step hk)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hk1] at hcomm
      dsimp only
      rw [show -(n + 1) = -n - 1 by ring]
      exact hcomm.symm
    · have hnJ : -n ∈ J := (timeRevPair_neg_mem_iff hJJ' n).mp (stepDomain_subset J' hn)
      have hn1J : -(n + 1) ∈ J := (timeRevPair_neg_mem_iff hJJ' (n + 1)).mp hn.2
      have hk_eq : -(n + 1) = -n - 1 := by ring
      have hcomm_ev := hd.comm_intEvol hJ hnJ (hk_eq ▸ hn1J) (by omega : -(n + 1) ≤ -n)
      have hiso_ev := hd.isIntKerIso_intEvol hJ hnJ (hk_eq ▸ hn1J) (by omega : -(n + 1) ≤ -n)
      have hpair := timeRevAdjoint_kerIso_and_back (by omega : n ≤ n + 1)
        (hd.idempotent (hk_eq ▸ hn1J)) (hd.idempotent hnJ) hcomm_ev hiso_ev
      simpa only [intEvol_add_one_self] using hpair.1
  · intro m hm n hn hnm
    have hmJ : -m ∈ J := (timeRevPair_neg_mem_iff hJJ' m).mp hm
    have hnJ : -n ∈ J := (timeRevPair_neg_mem_iff hJJ' n).mp hn
    have hcomp :
        (intEvol (fun k ↦ ContinuousLinearMap.adjoint (A (-k - 1))) m n).comp
            (ContinuousLinearMap.adjoint (P (-n))) =
          ContinuousLinearMap.adjoint ((intEvol A (-n) (-m)).comp (P (-m))) := by
      rw [intEvol_timeRevAdjoint, ← ContinuousLinearMap.adjoint_comp,
        hd.comm_intEvol hJ hnJ hmJ (by omega), ContinuousLinearMap.adjoint_comp]
    rw [hcomp, ContinuousLinearMap.adjoint.norm_map]
    have hsub : ((-n : ℤ) : ℝ) - ((-m : ℤ) : ℝ) = (m : ℝ) - (n : ℝ) := by push_cast; ring
    simpa only [hsub] using hd.norm_stable_le hnJ hmJ (by omega)
  · intro m hm n hn hmn
    have hmJ : -m ∈ J := (timeRevPair_neg_mem_iff hJJ' m).mp hm
    have hnJ : -n ∈ J := (timeRevPair_neg_mem_iff hJJ' n).mp hn
    have hpair := timeRevAdjoint_kerIso_and_back hmn (hd.idempotent hnJ) (hd.idempotent hmJ)
      (hd.comm_intEvol hJ hmJ hnJ (by omega)) (hd.isIntKerIso_intEvol hJ hmJ hnJ (by omega))
    rw [hpair.2, ContinuousLinearMap.adjoint.norm_map]
    have hsub : ((-m : ℤ) : ℝ) - ((-n : ℤ) : ℝ) = (n : ℝ) - (m : ℝ) := by push_cast; ring
    simpa only [hsub] using hd.norm_unstable_le hnJ hmJ (by omega)

/-- Time-reversed adjoint duality for explicit-constant discrete exponential dichotomies on
`{ℤ⁺, ℤ⁻, ℤ}`: `(A(n), P(n))` has constants `(K, α)` on `J` iff `(A(-n - 1)*, P(-n)*)` has
the same constants `(K, α)` on `J'`. -/
theorem hasIntExpDichotomyWith_timeRevAdjoint_iff {J J' : Set ℤ}
    (hJJ' : (J = Set.Ici 0 ∧ J' = Set.Iic 0) ∨ (J = Set.Iic 0 ∧ J' = Set.Ici 0) ∨
      (J = Set.univ ∧ J' = Set.univ))
    {A P : ℤ → H →L[𝕜] H} {K α : ℝ} :
    HasIntExpDichotomyWith J A P K α ↔
      HasIntExpDichotomyWith J' (fun n ↦ ContinuousLinearMap.adjoint (A (-n - 1)))
        (fun n ↦ ContinuousLinearMap.adjoint (P (-n))) K α := by
  refine ⟨hasIntExpDichotomyWith_timeRevAdjoint_mp hJJ', fun hd ↦ ?_⟩
  have hback := hasIntExpDichotomyWith_timeRevAdjoint_mp (timeRevPair_symm hJJ') hd
  have hA :
      (fun n : ℤ ↦ ContinuousLinearMap.adjoint
        (ContinuousLinearMap.adjoint (A (-(-n - 1) - 1)))) = A := by
    funext n
    have hn : -(-n - 1) - 1 = n := by ring
    rw [hn, ContinuousLinearMap.adjoint_adjoint]
  have hP :
      (fun n : ℤ ↦ ContinuousLinearMap.adjoint
        (ContinuousLinearMap.adjoint (P (-(-n))))) = P := by
    funext n
    rw [neg_neg, ContinuousLinearMap.adjoint_adjoint]
  simpa only [hA, hP] using hback

/-- Time-reversed adjoint duality for relative discrete exponential dichotomies on
`{ℤ⁺, ℤ⁻, ℤ}`. -/
theorem hasIntExpDichotomyRel_timeRevAdjoint_iff {J J' : Set ℤ}
    (hJJ' : (J = Set.Ici 0 ∧ J' = Set.Iic 0) ∨ (J = Set.Iic 0 ∧ J' = Set.Ici 0) ∨
      (J = Set.univ ∧ J' = Set.univ))
    {A P : ℤ → H →L[𝕜] H} :
    HasIntExpDichotomyRel J A P ↔
      HasIntExpDichotomyRel J' (fun n ↦ ContinuousLinearMap.adjoint (A (-n - 1)))
        (fun n ↦ ContinuousLinearMap.adjoint (P (-n))) := by
  simp only [hasIntExpDichotomyRel_iff, hasIntExpDichotomyWith_timeRevAdjoint_iff hJJ']

/-- Time-reversed adjoint duality for discrete exponential dichotomies on `{ℤ⁺, ℤ⁻, ℤ}`. -/
theorem hasIntExpDichotomy_timeRevAdjoint_iff {J J' : Set ℤ}
    (hJJ' : (J = Set.Ici 0 ∧ J' = Set.Iic 0) ∨ (J = Set.Iic 0 ∧ J' = Set.Ici 0) ∨
      (J = Set.univ ∧ J' = Set.univ))
    {A : ℤ → H →L[𝕜] H} :
    HasIntExpDichotomy J A ↔
      HasIntExpDichotomy J' (fun n ↦ ContinuousLinearMap.adjoint (A (-n - 1))) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨fun n ↦ ContinuousLinearMap.adjoint (P (-n)),
      (hasIntExpDichotomyRel_timeRevAdjoint_iff hJJ').mp hP⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨fun n ↦ ContinuousLinearMap.adjoint (Q (-n)),
      (hasIntExpDichotomyRel_timeRevAdjoint_iff hJJ').mpr ?_⟩
    have hQ' :
        (fun n : ℤ ↦ ContinuousLinearMap.adjoint
          (ContinuousLinearMap.adjoint (Q (-(-n))))) = Q := by
      funext n
      rw [neg_neg, ContinuousLinearMap.adjoint_adjoint]
    simpa only [hQ'] using hQ

end TimeRevAdjoint

/-! ### 3. Inverse-adjoint dichotomy duality -/

section InvAdjoint

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma intEvolAux_invAdjoint {J : Set ℤ} (hJ : J.OrdConnected) {A : ℤ → H →L[𝕜] H}
    (hunit : ∀ n ∈ stepDomain J, IsUnit (A n)) {n : ℤ} (hn : n ∈ J) :
    ∀ d : ℕ, n + (d : ℤ) ∈ J →
      intEvolAux (fun k ↦ ContinuousLinearMap.adjoint (clmInv (A k))) n d =
        ContinuousLinearMap.adjoint (clmInv (intEvol A (n + d) n))
  | 0, _ => by
      simp [clmInv_id, ContinuousLinearMap.adjoint_id]
  | d + 1, hmem => by
      have hprev : n + (d : ℤ) ∈ J := hJ.out hn hmem ⟨by omega, by omega⟩
      have hstep : n + (d : ℤ) ∈ stepDomain J :=
        mem_stepDomain_of_le_of_lt hJ hn hmem (by omega) (by omega)
      have hcast : n + ((d + 1 : ℕ) : ℤ) = (n + (d : ℤ)) + 1 := by push_cast; ring
      have hu_step : IsUnit (A (n + (d : ℤ))) := hunit _ hstep
      have hu_prev : IsUnit (intEvol A (n + (d : ℤ)) n) :=
        isUnit_intEvol_of_ordConnected hJ hunit hprev hn
      rw [intEvolAux_succ, intEvolAux_invAdjoint hJ hunit hn d hprev,
        ← ContinuousLinearMap.adjoint_comp, hcast, intEvol_add_one_left A (by omega),
        clmInv_comp_eq_of_isUnit hu_step hu_prev]

private lemma intEvol_invAdjoint {J : Set ℤ} (hJ : J.OrdConnected) {A : ℤ → H →L[𝕜] H}
    (hunit : ∀ n ∈ stepDomain J, IsUnit (A n)) {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hnm : n ≤ m) :
    intEvol (fun k ↦ ContinuousLinearMap.adjoint (clmInv (A k))) m n =
      ContinuousLinearMap.adjoint (clmInv (intEvol A m n)) := by
  have hm_eq : m = n + ((m - n).toNat : ℤ) := by omega
  rw [intEvol_def, intEvolAux_invAdjoint hJ hunit hn (m - n).toNat (hm_eq ▸ hm), ← hm_eq]

private lemma hasIntExpDichotomyWith_invAdjoint_mp {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → H →L[𝕜] H} (hunit : ∀ n ∈ stepDomain J, IsUnit (A n)) {K α : ℝ}
    (hd : HasIntExpDichotomyWith J A P K α) :
    HasIntExpDichotomyWith J (fun n ↦ ContinuousLinearMap.adjoint (clmInv (A n)))
      (fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (P n)) K α := by
  let B := fun n ↦ ContinuousLinearMap.adjoint (clmInv (A n))
  let Q := fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (P n)
  have hunitB : ∀ n ∈ stepDomain J, IsUnit (B n) := fun n hn ↦
    isUnit_adjoint (isUnit_clmInv (hunit n hn))
  refine ⟨hd.pos_K, hd.pos_α, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact isIdempotentElem_id_sub (isIdempotentElem_adjoint (hd.idempotent hn))
  · intro n hn
    have hcomm_inv := clmInv_comm_of_isUnit (hunit n hn) (hd.comm_step hn)
    have hcomm_adj := congrArg ContinuousLinearMap.adjoint hcomm_inv
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hcomm_adj
    have hcommQ : (B n).comp (Q n) = (Q (n + 1)).comp (B n) := by
      dsimp only [B, Q]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hcomm_adj]
    exact ⟨hcommQ, isIntKerIso_of_isUnit (hunitB n hn) hcommQ⟩
  · intro m hm n hn hnm
    have hu_ev : IsUnit (intEvol A m n) := isUnit_intEvol_of_ordConnected hJ hunit hm hn
    have hcomm_ev := hd.comm_intEvol hJ hm hn hnm
    have hcomm_inv := clmInv_comm_of_isUnit hu_ev hcomm_ev
    have hsub_comm :
        (ContinuousLinearMap.id 𝕜 H - P n).comp (clmInv (intEvol A m n)) =
          (clmInv (intEvol A m n)).comp (ContinuousLinearMap.id 𝕜 H - P m) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hcomm_inv]
    have hcomp :
        (intEvol B m n).comp (Q n) = ContinuousLinearMap.adjoint (intEvolBack A P n m) := by
      dsimp only [Q]
      rw [intEvol_invAdjoint hJ hunit hm hn hnm, ← ContinuousLinearMap.adjoint_id, ← map_sub,
        ← ContinuousLinearMap.adjoint_comp, hsub_comm,
        ← intEvolBack_eq_clmInv_comp hnm (hd.idempotent hm) hu_ev hcomm_ev]
    rw [hcomp, ContinuousLinearMap.adjoint.norm_map]
    exact hd.norm_unstable_le hn hm hnm
  · intro m hm n hn hmn
    have hu_ev : IsUnit (intEvol A n m) := isUnit_intEvol_of_ordConnected hJ hunit hn hm
    have hu_evB : IsUnit (intEvol B n m) := isUnit_intEvol_of_ordConnected hJ hunitB hn hm
    have hcomm_ev := hd.comm_intEvol hJ hn hm hmn
    have hcomm_evB : (intEvol B n m).comp (Q m) = (Q n).comp (intEvol B n m) := by
      refine intEvol_commute_proj_of_ordConnected hJ (fun k hk ↦ ?_) hn hm hmn
      have hcomm_inv := clmInv_comm_of_isUnit (hunit k hk) (hd.comm_step hk)
      have hcomm_adj := congrArg ContinuousLinearMap.adjoint hcomm_inv
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hcomm_adj
      dsimp only [B, Q]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hcomm_adj]
    rw [intEvolBack_eq_clmInv_comp hmn
        (isIdempotentElem_id_sub (isIdempotentElem_adjoint (hd.idempotent hn))) hu_evB hcomm_evB,
      intEvol_invAdjoint hJ hunit hn hm hmn, clmInv_adjoint_of_isUnit (isUnit_clmInv hu_ev)]
    have hinv_inv : clmInv (clmInv (intEvol A n m)) = intEvol A n m := by
      calc clmInv (clmInv (intEvol A n m))
          = (clmInv (clmInv (intEvol A n m))).comp
              ((clmInv (intEvol A n m)).comp (intEvol A n m)) := by
              rw [clmInv_comp_of_isUnit hu_ev, ContinuousLinearMap.comp_id]
        _ = ((clmInv (clmInv (intEvol A n m))).comp (clmInv (intEvol A n m))).comp
              (intEvol A n m) := by
              rw [ContinuousLinearMap.comp_assoc]
        _ = intEvol A n m := by
              rw [clmInv_comp_of_isUnit (isUnit_clmInv hu_ev), ContinuousLinearMap.id_comp]
    have hid_sub : ContinuousLinearMap.id 𝕜 H - Q n = ContinuousLinearMap.adjoint (P n) := by
      dsimp only [Q]
      exact sub_sub_cancel _ _
    rw [hinv_inv, hid_sub, ← ContinuousLinearMap.adjoint_comp, ← hcomm_ev,
      ContinuousLinearMap.adjoint.norm_map]
    exact hd.norm_stable_le hn hm hmn

/-- Inverse-adjoint duality for explicit-constant discrete exponential dichotomies on an
order-connected set `J ⊆ ℤ` with unit steps: `(A(n), P(n))` has constants `(K, α)` on `J` iff
`((A(n)⁻¹)*, Id - P(n)*)` has the same constants `(K, α)` on `J`. -/
theorem hasIntExpDichotomyWith_invAdjoint_iff {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → H →L[𝕜] H} (hunit : ∀ n ∈ stepDomain J, IsUnit (A n)) {K α : ℝ} :
    HasIntExpDichotomyWith J A P K α ↔
      HasIntExpDichotomyWith J (fun n ↦ ContinuousLinearMap.adjoint (clmInv (A n)))
        (fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (P n)) K α := by
  refine ⟨hasIntExpDichotomyWith_invAdjoint_mp hJ hunit, fun hd ↦ ?_⟩
  let B := fun n ↦ ContinuousLinearMap.adjoint (clmInv (A n))
  let Q := fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (P n)
  have hunitB : ∀ n ∈ stepDomain J, IsUnit (B n) := fun n hn ↦
    isUnit_adjoint (isUnit_clmInv (hunit n hn))
  have hback := hasIntExpDichotomyWith_invAdjoint_mp hJ hunitB hd
  have hQ_invol :
      (fun n : ℤ ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (Q n)) = P := by
    funext n
    dsimp only [Q]
    rw [map_sub, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_adjoint,
      sub_sub_cancel]
  have hB_agree :
      Set.EqOn (fun n ↦ ContinuousLinearMap.adjoint (clmInv (B n))) A (stepDomain J) := by
    intro n hn
    dsimp only [B]
    rw [clmInv_adjoint_of_isUnit (isUnit_clmInv (hunit n hn)),
      ContinuousLinearMap.adjoint_adjoint]
    calc clmInv (clmInv (A n))
        = (clmInv (clmInv (A n))).comp ((clmInv (A n)).comp (A n)) := by
            rw [clmInv_comp_of_isUnit (hunit n hn), ContinuousLinearMap.comp_id]
      _ = ((clmInv (clmInv (A n))).comp (clmInv (A n))).comp (A n) := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = A n := by
            rw [clmInv_comp_of_isUnit (isUnit_clmInv (hunit n hn)), ContinuousLinearMap.id_comp]
  rw [hQ_invol] at hback
  exact (HasIntExpDichotomyWith.congr_iff hJ hB_agree).mp hback

/-- Inverse-adjoint duality for relative discrete exponential dichotomies on an order-connected
set `J ⊆ ℤ` with unit steps. -/
theorem hasIntExpDichotomyRel_invAdjoint_iff {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → H →L[𝕜] H} (hunit : ∀ n ∈ stepDomain J, IsUnit (A n)) :
    HasIntExpDichotomyRel J A P ↔
      HasIntExpDichotomyRel J (fun n ↦ ContinuousLinearMap.adjoint (clmInv (A n)))
        (fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (P n)) := by
  simp only [hasIntExpDichotomyRel_iff, hasIntExpDichotomyWith_invAdjoint_iff hJ hunit]

/-- Inverse-adjoint duality for discrete exponential dichotomies on an order-connected set `J ⊆ ℤ`
with unit steps. -/
theorem hasIntExpDichotomy_invAdjoint_iff {J : Set ℤ} (hJ : J.OrdConnected)
    {A : ℤ → H →L[𝕜] H} (hunit : ∀ n ∈ stepDomain J, IsUnit (A n)) :
    HasIntExpDichotomy J A ↔
      HasIntExpDichotomy J (fun n ↦ ContinuousLinearMap.adjoint (clmInv (A n))) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (P n),
      (hasIntExpDichotomyRel_invAdjoint_iff hJ hunit).mp hP⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨fun n ↦ ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (Q n),
      (hasIntExpDichotomyRel_invAdjoint_iff hJ hunit).mpr ?_⟩
    have hQ' :
        (fun n : ℤ ↦ ContinuousLinearMap.id 𝕜 H -
          ContinuousLinearMap.adjoint
            (ContinuousLinearMap.id 𝕜 H - ContinuousLinearMap.adjoint (Q n))) = Q := by
      funext n
      rw [map_sub, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_adjoint,
        sub_sub_cancel]
    simpa only [hQ'] using hQ

end InvAdjoint

/-! ### 4. Range-sharing conjugated projections on `Set.Ici 0` -/

section ConjRangeSharing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private lemma comp_eq_of_isIdempotentElem_of_range_eq {P₁ P₂ : X →L[𝕜] X}
    (hP₁ : IsIdempotentElem P₁)
    (hrange : LinearMap.range (P₂ : X →ₗ[𝕜] X) = LinearMap.range (P₁ : X →ₗ[𝕜] X)) :
    P₁.comp P₂ = P₂ := by
  ext x
  have hx : P₂ x ∈ LinearMap.range (P₁ : X →ₗ[𝕜] X) := by
    rw [← hrange]
    exact ⟨x, rfl⟩
  rcases hx with ⟨y, hy⟩
  change P₁ (P₂ x) = P₂ x
  rw [← hy]
  exact DFunLike.congr_fun hP₁.eq y

private lemma exp_neg_mul_add_le_exp_neg_mul_sub {α : ℝ} (hα : 0 < α) {a b : ℤ} (hb : 0 ≤ b) :
    Real.exp (-α * ((a : ℝ) + (b : ℝ))) ≤ Real.exp (-α * ((a : ℝ) - (b : ℝ))) := by
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hα.le))
  linarith

/-- On `Set.Ici 0`, if `A` has invertible steps and admits an exponential dichotomy relative to
`P` with constants `(K, α)`, and `P₀` is any bounded idempotent with `range P₀ = range (P 0)`,
then `A` admits an exponential dichotomy on `Set.Ici 0` relative to
`n ↦ (intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n))` with constant
`K + K ^ 2 * ‖P₀ - P 0‖` and the same exponent `α`. -/
theorem HasIntExpDichotomyWith.conjRangeSharing_Ici_zero {A P : ℤ → X →L[𝕜] X} {K α : ℝ}
    (hd : HasIntExpDichotomyWith (Set.Ici 0) A P K α) (hunit : ∀ n : ℕ, IsUnit (A n))
    {P₀ : X →L[𝕜] X} (hP₀ : IsIdempotentElem P₀)
    (hrange : LinearMap.range (P₀ : X →ₗ[𝕜] X) = LinearMap.range (P 0 : X →ₗ[𝕜] X)) :
    HasIntExpDichotomyWith (Set.Ici 0) A
      (fun n ↦ (intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n)))
      (K + K ^ 2 * ‖P₀ - P 0‖) α := by
  let Q := fun n ↦ (intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n))
  let K' := K + K ^ 2 * ‖P₀ - P 0‖
  have hunit' : ∀ k ∈ stepDomain (Set.Ici 0), IsUnit (A k) := by
    intro k hk
    rw [stepDomain_Ici, Set.mem_Ici] at hk
    have hk_eq : k = (k.toNat : ℤ) := by omega
    rw [hk_eq]
    exact hunit k.toNat
  have h0 : (0 : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.mpr le_rfl
  have hP_zero : IsIdempotentElem (P 0) := hd.idempotent h0
  have hP0_P₀ : (P 0).comp P₀ = P₀ := comp_eq_of_isIdempotentElem_of_range_eq hP_zero hrange
  have hP₀_P0 : P₀.comp (P 0) = P 0 := comp_eq_of_isIdempotentElem_of_range_eq hP₀ hrange.symm
  have hdiff_left : (P 0).comp (P₀ - P 0) = P₀ - P 0 := by
    rw [ContinuousLinearMap.comp_sub, hP0_P₀, comp_self_of_isIdempotentElem hP_zero]
  have hdiff_right : (P₀ - P 0).comp (ContinuousLinearMap.id 𝕜 X - P 0) = P₀ - P 0 := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, ContinuousLinearMap.sub_comp,
      hP₀_P0, comp_self_of_isIdempotentElem hP_zero, sub_self, sub_zero]
  have hdiff_factor :
      ∀ {n : ℤ}, n ∈ Set.Ici (0 : ℤ) →
        Q n - P n =
          ((intEvol A n 0).comp (P 0)).comp ((P₀ - P 0).comp (intEvolBack A P 0 n)) := by
    intro n hn
    have hn0 : (0 : ℤ) ≤ n := Set.mem_Ici.mp hn
    have hu_n0 : IsUnit (intEvol A n 0) :=
      isUnit_intEvol_of_ordConnected Set.ordConnected_Ici hunit' hn h0
    have hinv_0n : intEvolInv A 0 n = clmInv (intEvol A n 0) := by
      rcases eq_or_lt_of_le hn0 with rfl | hlt
      · simp [clmInv_id]
      · exact intEvolInv_of_lt A hlt
    have hPn_eq : P n = (intEvol A n 0).comp ((P 0).comp (intEvolInv A 0 n)) := by
      rw [hinv_0n, ← ContinuousLinearMap.comp_assoc,
        hd.comm_intEvol Set.ordConnected_Ici hn h0 hn0, ContinuousLinearMap.comp_assoc,
        comp_clmInv_of_isUnit hu_n0, ContinuousLinearMap.comp_id]
    have hsub_comm :
        (ContinuousLinearMap.id 𝕜 X - P 0).comp (intEvolInv A 0 n) =
          (intEvolInv A 0 n).comp (ContinuousLinearMap.id 𝕜 X - P n) := by
      rw [hinv_0n, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
        clmInv_comm_of_isUnit hu_n0 (hd.comm_intEvol Set.ordConnected_Ici hn h0 hn0)]
    calc Q n - P n
        = (intEvol A n 0).comp ((P₀ - P 0).comp (intEvolInv A 0 n)) := by
            dsimp only [Q]
            rw [hPn_eq, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
      _ = (intEvol A n 0).comp
            (((P 0).comp ((P₀ - P 0).comp (ContinuousLinearMap.id 𝕜 X - P 0))).comp
              (intEvolInv A 0 n)) := by
            rw [hdiff_right, hdiff_left]
      _ = ((intEvol A n 0).comp (P 0)).comp
            ((P₀ - P 0).comp ((ContinuousLinearMap.id 𝕜 X - P 0).comp (intEvolInv A 0 n))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = ((intEvol A n 0).comp (P 0)).comp ((P₀ - P 0).comp (intEvolBack A P 0 n)) := by
            rw [hsub_comm, hinv_0n,
              ← intEvolBack_eq_clmInv_comp hn0 (hd.idempotent hn) hu_n0
                (hd.comm_intEvol Set.ordConnected_Ici hn h0 hn0)]
  have hK'_pos : 0 < K' :=
    add_pos_of_pos_of_nonneg hd.pos_K (mul_nonneg (sq_nonneg K) (norm_nonneg _))
  refine ⟨hK'_pos, hd.pos_α, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [isIdempotentElem_clm_iff]
    dsimp only [Q]
    calc ((intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n))).comp
          ((intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n)))
        = (intEvol A n 0).comp
            (P₀.comp (((intEvolInv A 0 n).comp (intEvol A n 0)).comp
              (P₀.comp (intEvolInv A 0 n)))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (intEvol A n 0).comp ((P₀.comp P₀).comp (intEvolInv A 0 n)) := by
            rw [← intEvolInv_of_le A (Set.mem_Ici.mp hn),
              intEvolInv_comp_symm_of_ordConnected Set.ordConnected_Ici hunit' h0 hn,
              ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
      _ = (intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n)) := by
            rw [comp_self_of_isIdempotentElem hP₀]
  · intro n hn
    have hn0 : (0 : ℤ) ≤ n := Set.mem_Ici.mp (stepDomain_subset _ hn)
    have hn1 : n + 1 ∈ Set.Ici (0 : ℤ) := hn.2
    have hcommQ : (A n).comp (Q n) = (Q (n + 1)).comp (A n) := by
      dsimp only [Q]
      have hleft : (A n).comp (intEvol A n 0) = intEvol A (n + 1) 0 :=
        (intEvol_add_one_left A hn0).symm
      have hright : (intEvolInv A 0 (n + 1)).comp (A n) = intEvolInv A 0 n := by
        rw [← intEvol_add_one_self A n, ← intEvolInv_of_le A (by omega : n ≤ n + 1),
          intEvolInv_comp_of_ordConnected Set.ordConnected_Ici hunit' h0 hn1
            (stepDomain_subset _ hn)]
      calc (A n).comp ((intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n)))
          = ((A n).comp (intEvol A n 0)).comp (P₀.comp (intEvolInv A 0 n)) := by
              rw [ContinuousLinearMap.comp_assoc]
        _ = (intEvol A (n + 1) 0).comp (P₀.comp ((intEvolInv A 0 (n + 1)).comp (A n))) := by
              rw [hleft, hright]
        _ = ((intEvol A (n + 1) 0).comp (P₀.comp (intEvolInv A 0 (n + 1)))).comp (A n) := by
              simp only [ContinuousLinearMap.comp_assoc]
    exact ⟨hcommQ, isIntKerIso_of_isUnit (hunit' n hn) hcommQ⟩
  · intro m hm n hn hnm
    have hn0 : (0 : ℤ) ≤ n := Set.mem_Ici.mp hn
    have hsplit :
        (intEvol A m n).comp (Q n) =
          (intEvol A m n).comp (P n) + (intEvol A m n).comp (Q n - P n) := by
      rw [← ContinuousLinearMap.comp_add, add_sub_cancel]
    have hrem :
        (intEvol A m n).comp (Q n - P n) =
          ((intEvol A m 0).comp (P 0)).comp ((P₀ - P 0).comp (intEvolBack A P 0 n)) := by
      rw [hdiff_factor hn, ← ContinuousLinearMap.comp_assoc (intEvol A m n),
        ← ContinuousLinearMap.comp_assoc (intEvol A m n), intEvol_comp A hn0 hnm]
    have hrem_norm :
        ‖(intEvol A m n).comp (Q n - P n)‖ ≤
          K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((m : ℝ) - (n : ℝ))) := by
      rw [hrem]
      have h1 : ‖(intEvol A m 0).comp (P 0)‖ ≤ K * Real.exp (-α * ((m : ℝ) - (0 : ℝ))) := by
        simpa only [Int.cast_zero] using hd.norm_stable_le hm h0 (hn0.trans hnm)
      have h2 : ‖intEvolBack A P 0 n‖ ≤ K * Real.exp (-α * ((n : ℝ) - (0 : ℝ))) := by
        simpa only [Int.cast_zero] using hd.norm_unstable_le h0 hn hn0
      calc ‖((intEvol A m 0).comp (P 0)).comp ((P₀ - P 0).comp (intEvolBack A P 0 n))‖
          ≤ ‖(intEvol A m 0).comp (P 0)‖ * ‖(P₀ - P 0).comp (intEvolBack A P 0 n)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(intEvol A m 0).comp (P 0)‖ * (‖P₀ - P 0‖ * ‖intEvolBack A P 0 n‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ (K * Real.exp (-α * ((m : ℝ) - (0 : ℝ)))) *
              (‖P₀ - P 0‖ * (K * Real.exp (-α * ((n : ℝ) - (0 : ℝ))))) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg hd.pos_K.le (Real.exp_pos _).le)
        _ = K ^ 2 * ‖P₀ - P 0‖ *
              (Real.exp (-α * ((m : ℝ) - (0 : ℝ))) * Real.exp (-α * ((n : ℝ) - (0 : ℝ)))) := by
              ring
        _ = K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((m : ℝ) + (n : ℝ))) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ ≤ K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((m : ℝ) - (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (exp_neg_mul_add_le_exp_neg_mul_sub hd.pos_α hn0)
                (mul_nonneg (sq_nonneg K) (norm_nonneg _))
    rw [hsplit]
    calc ‖(intEvol A m n).comp (P n) + (intEvol A m n).comp (Q n - P n)‖
        ≤ ‖(intEvol A m n).comp (P n)‖ + ‖(intEvol A m n).comp (Q n - P n)‖ := norm_add_le _ _
      _ ≤ K * Real.exp (-α * ((m : ℝ) - (n : ℝ))) +
            K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((m : ℝ) - (n : ℝ))) :=
            add_le_add (hd.norm_stable_le hm hn hnm) hrem_norm
      _ = (K + K ^ 2 * ‖P₀ - P 0‖) * Real.exp (-α * ((m : ℝ) - (n : ℝ))) := by ring
  · intro m hm n hn hmn
    have hm0 : (0 : ℤ) ≤ m := Set.mem_Ici.mp hm
    have hu_nm : IsUnit (intEvol A n m) :=
      isUnit_intEvol_of_ordConnected Set.ordConnected_Ici hunit' hn hm
    have hcommQ_nm : (intEvol A n m).comp (Q m) = (Q n).comp (intEvol A n m) := by
      refine intEvol_commute_proj_of_ordConnected Set.ordConnected_Ici (fun k hk ↦ ?_) hn hm hmn
      have hk0 : (0 : ℤ) ≤ k := Set.mem_Ici.mp (stepDomain_subset _ hk)
      dsimp only [Q]
      have hleft : (A k).comp (intEvol A k 0) = intEvol A (k + 1) 0 :=
        (intEvol_add_one_left A hk0).symm
      have hright : (intEvolInv A 0 (k + 1)).comp (A k) = intEvolInv A 0 k := by
        rw [← intEvol_add_one_self A k, ← intEvolInv_of_le A (by omega : k ≤ k + 1),
          intEvolInv_comp_of_ordConnected Set.ordConnected_Ici hunit' h0 hk.2
            (stepDomain_subset _ hk)]
      calc (A k).comp ((intEvol A k 0).comp (P₀.comp (intEvolInv A 0 k)))
          = ((A k).comp (intEvol A k 0)).comp (P₀.comp (intEvolInv A 0 k)) := by
              rw [ContinuousLinearMap.comp_assoc]
        _ = (intEvol A (k + 1) 0).comp (P₀.comp ((intEvolInv A 0 (k + 1)).comp (A k))) := by
              rw [hleft, hright]
        _ = ((intEvol A (k + 1) 0).comp (P₀.comp (intEvolInv A 0 (k + 1)))).comp (A k) := by
              simp only [ContinuousLinearMap.comp_assoc]
    have hQ_id : IsIdempotentElem (Q n) := by
      rw [isIdempotentElem_clm_iff]
      dsimp only [Q]
      calc ((intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n))).comp
            ((intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n)))
          = (intEvol A n 0).comp
              (P₀.comp (((intEvolInv A 0 n).comp (intEvol A n 0)).comp
                (P₀.comp (intEvolInv A 0 n)))) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = (intEvol A n 0).comp ((P₀.comp P₀).comp (intEvolInv A 0 n)) := by
              rw [← intEvolInv_of_le A (Set.mem_Ici.mp hn),
                intEvolInv_comp_symm_of_ordConnected Set.ordConnected_Ici hunit' h0 hn,
                ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
        _ = (intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n)) := by
              rw [comp_self_of_isIdempotentElem hP₀]
    have hback_diff :
        intEvolBack A Q m n - intEvolBack A P m n =
          -(((intEvol A m 0).comp (P 0)).comp ((P₀ - P 0).comp (intEvolBack A P 0 n))) := by
      rw [intEvolBack_eq_clmInv_comp hmn hQ_id hu_nm hcommQ_nm,
        intEvolBack_eq_clmInv_comp hmn (hd.idempotent hn) hu_nm
          (hd.comm_intEvol Set.ordConnected_Ici hn hm hmn),
        ← ContinuousLinearMap.comp_sub]
      have hsubP :
          (ContinuousLinearMap.id 𝕜 X - Q n) - (ContinuousLinearMap.id 𝕜 X - P n) =
            -(Q n - P n) := by abel
      rw [hsubP, ContinuousLinearMap.comp_neg, hdiff_factor hn,
        ← ContinuousLinearMap.comp_assoc (clmInv (intEvol A n m)),
        ← ContinuousLinearMap.comp_assoc (clmInv (intEvol A n m)),
        ← intEvol_comp A hm0 hmn, ← ContinuousLinearMap.comp_assoc (clmInv (intEvol A n m)),
        clmInv_comp_of_isUnit hu_nm, ContinuousLinearMap.id_comp]
    have hrem_norm :
        ‖intEvolBack A Q m n - intEvolBack A P m n‖ ≤
          K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((n : ℝ) - (m : ℝ))) := by
      rw [hback_diff, norm_neg]
      have h1 : ‖(intEvol A m 0).comp (P 0)‖ ≤ K * Real.exp (-α * ((m : ℝ) - (0 : ℝ))) := by
        simpa only [Int.cast_zero] using hd.norm_stable_le hm h0 hm0
      have h2 : ‖intEvolBack A P 0 n‖ ≤ K * Real.exp (-α * ((n : ℝ) - (0 : ℝ))) := by
        simpa only [Int.cast_zero] using hd.norm_unstable_le h0 hn (hm0.trans hmn)
      calc ‖((intEvol A m 0).comp (P 0)).comp ((P₀ - P 0).comp (intEvolBack A P 0 n))‖
          ≤ ‖(intEvol A m 0).comp (P 0)‖ * ‖(P₀ - P 0).comp (intEvolBack A P 0 n)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(intEvol A m 0).comp (P 0)‖ * (‖P₀ - P 0‖ * ‖intEvolBack A P 0 n‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ (K * Real.exp (-α * ((m : ℝ) - (0 : ℝ)))) *
              (‖P₀ - P 0‖ * (K * Real.exp (-α * ((n : ℝ) - (0 : ℝ))))) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg hd.pos_K.le (Real.exp_pos _).le)
        _ = K ^ 2 * ‖P₀ - P 0‖ *
              (Real.exp (-α * ((n : ℝ) - (0 : ℝ))) * Real.exp (-α * ((m : ℝ) - (0 : ℝ)))) := by
              ring
        _ = K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((n : ℝ) + (m : ℝ))) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ ≤ K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((n : ℝ) - (m : ℝ))) :=
              mul_le_mul_of_nonneg_left (exp_neg_mul_add_le_exp_neg_mul_sub hd.pos_α hm0)
                (mul_nonneg (sq_nonneg K) (norm_nonneg _))
    have htri :
        intEvolBack A Q m n =
          intEvolBack A P m n + (intEvolBack A Q m n - intEvolBack A P m n) :=
      (add_sub_cancel _ _).symm
    rw [htri]
    calc ‖intEvolBack A P m n + (intEvolBack A Q m n - intEvolBack A P m n)‖
        ≤ ‖intEvolBack A P m n‖ + ‖intEvolBack A Q m n - intEvolBack A P m n‖ := norm_add_le _ _
      _ ≤ K * Real.exp (-α * ((n : ℝ) - (m : ℝ))) +
            K ^ 2 * ‖P₀ - P 0‖ * Real.exp (-α * ((n : ℝ) - (m : ℝ))) :=
            add_le_add (hd.norm_unstable_le hm hn hmn) hrem_norm
      _ = (K + K ^ 2 * ‖P₀ - P 0‖) * Real.exp (-α * ((n : ℝ) - (m : ℝ))) := by ring

/-- Relative dichotomy stability on `Set.Ici 0` under replacing `P(n)` by the conjugated
projection family `Φ_A(n, 0) P₀ Φ_A(0, n)` for any idempotent `P₀` with
`range P₀ = range (P 0)`. -/
theorem HasIntExpDichotomyRel.conjRangeSharing_Ici_zero {A P : ℤ → X →L[𝕜] X}
    (hd : HasIntExpDichotomyRel (Set.Ici 0) A P) (hunit : ∀ n : ℕ, IsUnit (A n))
    {P₀ : X →L[𝕜] X} (hP₀ : IsIdempotentElem P₀)
    (hrange : LinearMap.range (P₀ : X →ₗ[𝕜] X) = LinearMap.range (P 0 : X →ₗ[𝕜] X)) :
    HasIntExpDichotomyRel (Set.Ici 0) A
      (fun n ↦ (intEvol A n 0).comp (P₀.comp (intEvolInv A 0 n))) :=
  let ⟨_, α, h⟩ := hd
  ⟨_, α, h.conjRangeSharing_Ici_zero hunit hP₀ hrange⟩

end ConjRangeSharing

/-! ### 5. Hilbert-space Cantor weak diagonal extraction -/

section CantorWeakExtraction

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma strictMono_diag_of_step {σ : ℕ → ℕ → ℕ} (hσ₀ : StrictMono (σ 0))
    (hstep : ∀ m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ (m + 1) = (σ m) ∘ τ) :
    StrictMono (fun j ↦ σ (j + 1) j) := by
  have hσ_mono : ∀ m : ℕ, StrictMono (σ m) := by
    intro m
    induction m with
    | zero => exact hσ₀
    | succ m ih =>
        rcases hstep m with ⟨τ, hτ, heq⟩
        rw [heq]
        exact ih.comp hτ
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rcases hstep (j + 1) with ⟨τ, hτ, heq⟩
  rw [heq, Function.comp_apply]
  exact (hσ_mono (j + 1)) (lt_of_lt_of_le (Nat.lt_succ_self j) (hτ.id_le (j + 1)))

private lemma tendsto_diag_of_step {M : Type*} [TopologicalSpace M] {f : ℕ → ℕ → M}
    {σ : ℕ → ℕ → ℕ} {c : ℕ → M}
    (hstep : ∀ m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ (m + 1) = (σ m) ∘ τ)
    (hlim : ∀ m : ℕ, Tendsto (fun j ↦ f m (σ (m + 1) j)) atTop (𝓝 (c m))) (m : ℕ) :
    Tendsto (fun j ↦ f m (σ (j + 1) j)) atTop (𝓝 (c m)) := by
  have htail : ∀ d : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ σ (m + 1 + d) = (σ (m + 1)) ∘ ρ := by
    intro d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        rcases ih with ⟨ρ, hρ, heq⟩
        rcases hstep (m + 1 + d) with ⟨τ, hτ, hnext⟩
        have hidx : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
        rw [hidx, hnext, heq, Function.comp_assoc]
        exact ⟨ρ ∘ τ, hρ.comp hτ, rfl⟩
  choose ρ hρ hρ_eq using htail
  have htend_idx : Tendsto (fun d : ℕ ↦ ρ d (d + m)) atTop atTop :=
    tendsto_atTop_mono (fun d ↦ (hρ d).id_le (d + m)) (tendsto_add_atTop_nat m)
  rw [← tendsto_add_atTop_iff_nat m]
  have heq_fn : (fun d : ℕ ↦ f m (σ (d + m + 1) (d + m))) =
      (fun r ↦ f m (σ (m + 1) r)) ∘ (fun d ↦ ρ d (d + m)) := by
    funext d
    have hidx : d + m + 1 = m + 1 + d := by omega
    rw [Function.comp_apply, hidx, hρ_eq d, Function.comp_apply]
  rw [heq_fn]
  exact (hlim m).comp htend_idx

private lemma cantor_diag_compact {M : Type*} [TopologicalSpace M] [FirstCountableTopology M]
    (f : ℕ → ℕ → M) (S : ℕ → Set M) (hS : ∀ m, IsCompact (S m)) (hf : ∀ m k, f m k ∈ S m) :
    ∃ (ψ : ℕ → ℕ) (c : ℕ → M),
      StrictMono ψ ∧ ∀ m, Tendsto (fun j ↦ f m (ψ j)) atTop (𝓝 (c m)) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun m g ↦
    StrictMono g ∧ ∃ c ∈ S m, Tendsto (fun j ↦ f m (g j)) atTop (𝓝 c)
  have hchoose : ∀ (m : ℕ) (g : ℕ → ℕ), StrictMono g →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P m (g ∘ τ) := by
    intro m g hg
    obtain ⟨c, hcS, τ, hτ, hlim⟩ := (hS m).tendsto_subseq fun k ↦ hf m (g k)
    exact ⟨τ, hτ, hg.comp hτ, c, hcS, hlim⟩
  let seq : ℕ → Σ' g : ℕ → ℕ, StrictMono g :=
    @Nat.rec (fun _ : ℕ ↦ Σ' g : ℕ → ℕ, StrictMono g) ⟨id, strictMono_id⟩ fun m ih ↦
      let τ := Classical.choose (hchoose m ih.1 ih.2)
      let hτ := Classical.choose_spec (hchoose m ih.1 ih.2)
      ⟨ih.1 ∘ τ, ih.2.comp hτ.1⟩
  let σ : ℕ → ℕ → ℕ := fun m ↦ (seq m).1
  have hstep : ∀ m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ (m + 1) = (σ m) ∘ τ := by
    intro m
    refine ⟨Classical.choose (hchoose m (seq m).1 (seq m).2),
      (Classical.choose_spec (hchoose m (seq m).1 (seq m).2)).1, rfl⟩
  have hlim_ex : ∀ m : ℕ, ∃ c : M, Tendsto (fun j ↦ f m (σ (m + 1) j)) atTop (𝓝 c) := by
    intro m
    rcases (Classical.choose_spec (hchoose m (seq m).1 (seq m).2)).2.2 with ⟨c, _, hlim⟩
    exact ⟨c, hlim⟩
  choose c hc using hlim_ex
  exact ⟨fun j ↦ σ (j + 1) j, c, strictMono_diag_of_step strictMono_id hstep,
    tendsto_diag_of_step hstep hc⟩

private lemma exists_subseq_tendsto_inner_single (u : ℕ → H) {D : ℝ} (hD : 0 ≤ D)
    (hbdd : ∀ k : ℕ, ‖u k‖ ≤ D) :
    ∃ (ψ : ℕ → ℕ) (u₀ : H), StrictMono ψ ∧ ‖u₀‖ ≤ D ∧
      ∀ w : H, Tendsto (fun j ↦ inner 𝕜 w (u (ψ j))) atTop (𝓝 (inner 𝕜 w u₀)) := by
  obtain ⟨ψ, c, hψ, hc⟩ := cantor_diag_compact (fun m k ↦ inner 𝕜 (u m) (u k))
    (fun m ↦ Metric.closedBall (0 : 𝕜) (‖u m‖ * D))
    (fun m ↦ isCompact_closedBall 0 _)
    (fun m k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hbdd k) (norm_nonneg _)))
  let U₀ : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range u)
  have hU₀_conv : ∀ y ∈ U₀, ∃ l : 𝕜, Tendsto (fun j ↦ inner 𝕜 y (u (ψ j))) atTop (𝓝 l) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨m, rfl⟩
        exact ⟨c m, hc m⟩
    | zero =>
        exact ⟨0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨l₁, hl₁⟩
        rcases ih₂ with ⟨l₂, hl₂⟩
        refine ⟨l₁ + l₂, ?_⟩
        simp only [inner_add_left]
        exact hl₁.add hl₂
    | smul a y₁ _ ih₁ =>
        rcases ih₁ with ⟨l₁, hl₁⟩
        refine ⟨starRingEnd 𝕜 a * l₁, ?_⟩
        simp only [inner_smul_left]
        exact tendsto_const_nhds.mul hl₁
  let V : Submodule 𝕜 H := U₀.topologicalClosure
  have hV_conv : ∀ y ∈ V, ∃ l : 𝕜, Tendsto (fun j ↦ inner 𝕜 y (u (ψ j))) atTop (𝓝 l) := by
    intro y hy
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hD1 : 0 < D + 1 := by linarith
    have hδ : 0 < ε / (3 * (D + 1)) := div_pos hε (mul_pos (by norm_num) hD1)
    obtain ⟨y₀, hy₀U, hy₀_dist⟩ := Metric.mem_closure_iff.mp hy (ε / (3 * (D + 1))) hδ
    rw [dist_eq_norm] at hy₀_dist
    obtain ⟨l₀, hl₀⟩ := hU₀_conv y₀ hy₀U
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl₀.cauchySeq (ε / 3) (div_pos hε (by norm_num))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have herr_step : ∀ k : ℕ, ‖inner 𝕜 (y - y₀) (u (ψ k))‖ < ε / 3 := fun k ↦ by
      calc ‖inner 𝕜 (y - y₀) (u (ψ k))‖
          ≤ ‖y - y₀‖ * ‖u (ψ k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖y - y₀‖ * D := mul_le_mul_of_nonneg_left (hbdd (ψ k)) (norm_nonneg _)
        _ ≤ (ε / (3 * (D + 1))) * D := mul_le_mul_of_nonneg_right hy₀_dist.le hD
        _ < ε / 3 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (mul_pos (by norm_num) hD1) (by norm_num)]
              nlinarith
    have h_i : inner 𝕜 y (u (ψ i)) - inner 𝕜 y₀ (u (ψ i)) = inner 𝕜 (y - y₀) (u (ψ i)) :=
      (inner_sub_left y y₀ (u (ψ i))).symm
    have h_j : inner 𝕜 y₀ (u (ψ j)) - inner 𝕜 y (u (ψ j)) = -inner 𝕜 (y - y₀) (u (ψ j)) := by
      rw [← inner_sub_left, ← inner_neg_left, neg_sub]
    rw [dist_eq_norm]
    have hdecomp :
        inner 𝕜 y (u (ψ i)) - inner 𝕜 y (u (ψ j)) =
          (inner 𝕜 y (u (ψ i)) - inner 𝕜 y₀ (u (ψ i))) +
            ((inner 𝕜 y₀ (u (ψ i)) - inner 𝕜 y₀ (u (ψ j))) +
              (inner 𝕜 y₀ (u (ψ j)) - inner 𝕜 y (u (ψ j)))) := by ring
    rw [hdecomp, h_i, h_j]
    have hN_ij : ‖inner 𝕜 y₀ (u (ψ i)) - inner 𝕜 y₀ (u (ψ j))‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN i hi j hj
    calc ‖inner 𝕜 (y - y₀) (u (ψ i)) +
            ((inner 𝕜 y₀ (u (ψ i)) - inner 𝕜 y₀ (u (ψ j))) + -inner 𝕜 (y - y₀) (u (ψ j)))‖
        ≤ ‖inner 𝕜 (y - y₀) (u (ψ i))‖ +
            ‖(inner 𝕜 y₀ (u (ψ i)) - inner 𝕜 y₀ (u (ψ j))) + -inner 𝕜 (y - y₀) (u (ψ j))‖ :=
            norm_add_le _ _
      _ ≤ ‖inner 𝕜 (y - y₀) (u (ψ i))‖ +
            (‖inner 𝕜 y₀ (u (ψ i)) - inner 𝕜 y₀ (u (ψ j))‖ + ‖inner 𝕜 (y - y₀) (u (ψ j))‖) := by
            gcongr
            exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add (herr_step i) (add_lt_add hN_ij (herr_step j))
      _ = ε := by ring
  choose ℓ hℓ using hV_conv
  have hℓ_add : ∀ y₁ (hy₁ : y₁ ∈ V) y₂ (hy₂ : y₂ ∈ V),
      ℓ (y₁ + y₂) (V.add_mem hy₁ hy₂) = ℓ y₁ hy₁ + ℓ y₂ hy₂ := by
    intro y₁ hy₁ y₂ hy₂
    have h1 : Tendsto (fun j ↦ inner 𝕜 (y₁ + y₂) (u (ψ j))) atTop
        (𝓝 (ℓ (y₁ + y₂) (V.add_mem hy₁ hy₂))) := hℓ _ _
    have h2 : Tendsto (fun j ↦ inner 𝕜 (y₁ + y₂) (u (ψ j))) atTop (𝓝 (ℓ y₁ hy₁ + ℓ y₂ hy₂)) := by
      simp only [inner_add_left]
      exact (hℓ y₁ hy₁).add (hℓ y₂ hy₂)
    exact tendsto_nhds_unique h1 h2
  have hℓ_smul : ∀ (a : 𝕜) y (hy : y ∈ V),
      ℓ (a • y) (V.smul_mem a hy) = starRingEnd 𝕜 a * ℓ y hy := by
    intro a y hy
    have h1 : Tendsto (fun j ↦ inner 𝕜 (a • y) (u (ψ j))) atTop
        (𝓝 (ℓ (a • y) (V.smul_mem a hy))) := hℓ _ _
    have h2 : Tendsto (fun j ↦ inner 𝕜 (a • y) (u (ψ j))) atTop
        (𝓝 (starRingEnd 𝕜 a * ℓ y hy)) := by
      simp only [inner_smul_left]
      exact tendsto_const_nhds.mul (hℓ y hy)
    exact tendsto_nhds_unique h1 h2
  have hℓ_norm : ∀ y (hy : y ∈ V), ‖ℓ y hy‖ ≤ D * ‖y‖ := by
    intro y hy
    refine le_of_tendsto (hℓ y hy).norm (Eventually.of_forall fun j ↦ ?_)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hbdd (ψ j)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have := V.isClosed_topologicalClosure.completeSpace_coe
  let PV : H →L[𝕜] H := V.starProjection
  have hPV_mem : ∀ w : H, PV w ∈ V := fun w ↦ V.starProjection_apply_mem w
  have hPV_norm : ∀ w : H, ‖PV w‖ ≤ ‖w‖ := fun w ↦ by
    calc ‖PV w‖ ≤ ‖PV‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right V.starProjection_norm_le (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  let φ_lin : H →ₗ[𝕜] 𝕜 :=
    { toFun := fun w ↦ starRingEnd 𝕜 (ℓ (PV w) (hPV_mem w))
      map_add' := fun w₁ w₂ ↦ by
        have hsum : PV (w₁ + w₂) = PV w₁ + PV w₂ := map_add PV w₁ w₂
        have heq : ℓ (PV (w₁ + w₂)) (hPV_mem (w₁ + w₂)) =
            ℓ (PV w₁ + PV w₂) (V.add_mem (hPV_mem w₁) (hPV_mem w₂)) := by
          congr 1
        rw [heq, hℓ_add, map_add]
      map_smul' := fun a w ↦ by
        have hsmul : PV (a • w) = a • PV w := map_smul PV a w
        have heq : ℓ (PV (a • w)) (hPV_mem (a • w)) =
            ℓ (a • PV w) (V.smul_mem a (hPV_mem w)) := by
          congr 1
        rw [heq, hℓ_smul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
          smul_eq_mul] }
  let φ_func : StrongDual 𝕜 H :=
    φ_lin.mkContinuous D fun w ↦ by
      change ‖starRingEnd 𝕜 (ℓ (PV w) (hPV_mem w))‖ ≤ D * ‖w‖
      rw [RCLike.norm_conj]
      exact (hℓ_norm (PV w) (hPV_mem w)).trans (mul_le_mul_of_nonneg_left (hPV_norm w) hD)
  let u₀ : H := (InnerProductSpace.toDual 𝕜 H).symm φ_func
  have hu₀_norm : ‖u₀‖ ≤ D := by
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hD _
  refine ⟨ψ, u₀, hψ, hu₀_norm, fun w ↦ ?_⟩
  have hinner_u₀ : inner 𝕜 w u₀ = ℓ (PV w) (hPV_mem w) := by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    change starRingEnd 𝕜 (starRingEnd 𝕜 (ℓ (PV w) (hPV_mem w))) = ℓ (PV w) (hPV_mem w)
    exact starRingEnd_self_apply _
  have hinner_proj : ∀ j : ℕ, inner 𝕜 w (u (ψ j)) = inner 𝕜 (PV w) (u (ψ j)) := by
    intro j
    have horth : w - PV w ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hu_mem : u (ψ j) ∈ V :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ j, rfl⟩)
    have hzero : inner 𝕜 (w - PV w) (u (ψ j)) = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal V (w - PV w)).mp horth (u (ψ j)) hu_mem)
    have hdecomp :
        inner 𝕜 w (u (ψ j)) = inner 𝕜 (PV w) (u (ψ j)) + inner 𝕜 (w - PV w) (u (ψ j)) := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hdecomp, hzero, add_zero]
  simp_rw [hinner_proj]
  rw [hinner_u₀]
  exact hℓ (PV w) (hPV_mem w)

/-- Cantor weak diagonal extraction in a Hilbert space: every uniformly bounded sequence
`x : ℕ → ℤ → H` (`‖x k n‖ ≤ D`) admits a strictly increasing subsequence `φ : ℕ → ℕ` and a
limit sequence `x₀ : ℤ → H` with `‖x₀ n‖ ≤ D` such that `inner 𝕜 w (x (φ j) n) → inner 𝕜 w (x₀ n)`
for every `n : ℤ` and `w : H`. -/
theorem exists_subseq_tendsto_inner_int (x : ℕ → ℤ → H) {D : ℝ} (hD : 0 ≤ D)
    (hbdd : ∀ k : ℕ, ∀ n : ℤ, ‖x k n‖ ≤ D) :
    ∃ (φ : ℕ → ℕ) (x₀ : ℤ → H), StrictMono φ ∧ (∀ n : ℤ, ‖x₀ n‖ ≤ D) ∧
      ∀ n : ℤ, ∀ w : H,
        Filter.Tendsto (fun j ↦ inner 𝕜 w (x (φ j) n))
          Filter.atTop (nhds (inner 𝕜 w (x₀ n))) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let P : ℕ → (ℕ → ℕ) → Prop := fun m g ↦
    StrictMono g ∧ ∃ y : H, ‖y‖ ≤ D ∧
      ∀ w : H, Tendsto (fun j ↦ inner 𝕜 w (x (g j) (e m))) atTop (𝓝 (inner 𝕜 w y))
  have hchoose : ∀ (m : ℕ) (g : ℕ → ℕ), StrictMono g →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P m (g ∘ τ) := by
    intro m g hg
    obtain ⟨τ, y, hτ, hyD, hlim⟩ :=
      exists_subseq_tendsto_inner_single (𝕜 := 𝕜) (fun j ↦ x (g j) (e m)) hD
        fun j ↦ hbdd (g j) (e m)
    exact ⟨τ, hτ, hg.comp hτ, y, hyD, hlim⟩
  let seq : ℕ → Σ' g : ℕ → ℕ, StrictMono g :=
    @Nat.rec (fun _ : ℕ ↦ Σ' g : ℕ → ℕ, StrictMono g) ⟨id, strictMono_id⟩ fun m ih ↦
      let τ := Classical.choose (hchoose m ih.1 ih.2)
      let hτ := Classical.choose_spec (hchoose m ih.1 ih.2)
      ⟨ih.1 ∘ τ, ih.2.comp hτ.1⟩
  let σ : ℕ → ℕ → ℕ := fun m ↦ (seq m).1
  have hstep : ∀ m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ (m + 1) = (σ m) ∘ τ := by
    intro m
    refine ⟨Classical.choose (hchoose m (seq m).1 (seq m).2),
      (Classical.choose_spec (hchoose m (seq m).1 (seq m).2)).1, rfl⟩
  have hy_ex : ∀ m : ℕ, ∃ y : H, ‖y‖ ≤ D ∧
      ∀ w : H, Tendsto (fun j ↦ inner 𝕜 w (x (σ (m + 1) j) (e m))) atTop (𝓝 (inner 𝕜 w y)) := by
    intro m
    rcases (Classical.choose_spec (hchoose m (seq m).1 (seq m).2)).2.2 with ⟨y, hyD, hlim⟩
    exact ⟨y, hyD, hlim⟩
  choose y hyD hy_lim using hy_ex
  let φ : ℕ → ℕ := fun j ↦ σ (j + 1) j
  let x₀ : ℤ → H := fun n ↦ y (e.symm n)
  refine ⟨φ, x₀, strictMono_diag_of_step strictMono_id hstep, fun n ↦ hyD (e.symm n), ?_⟩
  intro n w
  have hidx : e (e.symm n) = n := e.apply_symm_apply n
  have hlim_m := tendsto_diag_of_step (f := fun m k ↦ inner 𝕜 w (x k (e m))) hstep
    (fun m ↦ hy_lim m w) (e.symm n)
  simpa only [x₀, hidx] using hlim_m

end CantorWeakExtraction

end PaperLib.Dynamics
