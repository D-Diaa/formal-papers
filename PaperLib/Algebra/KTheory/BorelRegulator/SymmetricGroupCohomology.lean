/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.InvariantExteriorBasis
public import PaperLib.Algebra.Lie.SymmetricPairCohomology

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.AlternatingMap
import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Symmetric-Pair Group-Invariant Relative Lie Cohomology for `SL_N(ℝ)` and `SL_N(ℂ)`

Building directly on `PaperLib.Algebra.KTheory.BorelRegulator.InvariantExteriorBasis` and
`PaperLib.Algebra.Lie.SymmetricPairCohomology`, this module establishes the Cartan symmetric-pair
relative Chevalley–Eilenberg cohomology theorem for group-invariant cochains and computes
$H^q(\mathfrak{sl}_N(\mathbb{R}), (\mathfrak{so}(N), \mathrm{SO}(N)); \mathbb{R})$ and
$H^q(\mathfrak{sl}_N(\mathbb{C}), (\mathfrak{su}(N), \mathrm{SU}(N)); \mathbb{R})$ as exterior
algebras on strictly odd-degree generators throughout the stable range $q < N$
(É. Cartan, 1929; C. Chevalley and S. Eilenberg, *Trans. Amer. Math. Soc.* **63** (1948), 85–124;
H. Cartan, *Colloque de Topologie*, Bruxelles, 1950, 15–27; A. Borel, *Ann. Sci. Éc. Norm. Supér.*
(4) **7** (1974), 235–272, §§7–11):

1. **Cartan Symmetric-Pair Theorem for Group-Invariant Relative Cohomology**:
   `groupD_eq_zero_of_isSymmetricDecomposition`, `symmetricGroupCohomologyEquivGroupCochain`,
   `invAlternatingSubmodule`, and `symmetricGroupCochainEquivInvComplement`.
2. **Real Special Linear Pair `(𝔰𝔩_N(ℝ), (𝔰𝔬(N), SO(N)))`**:
   `RealSO`, `soSlReal`, `symmSlReal`, `realSl_isSymmetricDecomposition`, `realSOAdjointRep`,
   `symmSlRealEquivCartan`, `lieDeriv_so_eq_zero_of_mem_weylInv`, `realSlRelCohomology`,
   `realSl_groupD_eq_zero`, `realSlRelCohomologyEquivInv`, `realSlRelCohomologyEquivExterior`,
   and `realSlRelCohomologyEquivStableExterior`.
3. **Complex Special Linear Pair `(𝔰𝔩_N(ℂ), (𝔰𝔲(N), SU(N)))`**:
   `complexSl_isSymmetricDecomposition`, `complexSUAdjointRep`, `complexAntiFixedEquivHermCartan`,
   `lieDeriv_su_eq_zero_of_mem_unitaryInv`, `complexSlRelCohomology`, `complexSl_groupD_eq_zero`,
   `complexSlRelCohomologyEquivInv`, `complexSlRelCohomologyEquivSuInv`,
   `complexSlRelCohomologyEquivExterior`, and `complexSlRelCohomologyEquivStableExterior`.
-/

public noncomputable section

open CategoryTheory Matrix Equiv LieAlgebra LieModule.RelativeCohomology
open PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.ExteriorHopfPrimitives
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms
open PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra
open PaperLib.Algebra.KTheory.BorelRegulator.TraceWedgeIndependence
open PaperLib.Algebra.KTheory.BorelRegulator.InvariantExteriorBasis
open PaperLib.Algebra.Lie.SymmetricPairCohomology
open scoped Matrix PaperLib.NumberTheory.Iwasawa.BorelRegulator LieAlgebra

namespace PaperLib.Algebra.KTheory.BorelRegulator.SymmetricGroupCohomology

/-! ### 1. Cartan Symmetric-Pair Theorem for Group-Invariant Relative Cohomology -/

/-- Submodule of `G`-invariant alternating `q`-forms `Hom_G(Λ^q P, M)` on a `G`-module `P`
(`\label{def:br-cdl-inv-alt}`). -/
@[expose] def invAlternatingSubmodule (R G P M : Type*) [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (ρP : G → (P →ₗ[R] P)) (q : ℕ) : Submodule R (P [⋀^Fin q]→ₗ[R] M) where
  carrier := {η | ∀ g : G, η.compLinearMap (ρP g) = η}
  zero_mem' _ := AlternatingMap.zero_compLinearMap _
  add_mem' {η₁ η₂} h₁ h₂ g := by rw [AlternatingMap.add_compLinearMap, h₁ g, h₂ g]
  smul_mem' c {η} hη g := by
    ext v; simp only [smul_apply, AlternatingMap.compLinearMap_apply]
    have hv := AlternatingMap.congr_fun (hη g) v
    simpa [AlternatingMap.compLinearMap_apply] using congrArg (c • ·) hv

section GeneralSymmetricGroupCohomology

variable {R G 𝔤 M : Type*} [CommRing R] [Group G] [LieRing 𝔤] [LieAlgebra R 𝔤]
variable {𝔨 : LieSubalgebra R 𝔤} {𝔭 : Submodule R 𝔤}
variable [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M]

/-- **Cartan Symmetric-Pair Vanishing for Group-Invariant Relative Cochains**: if `(𝔨, 𝔭)` is a
symmetric decomposition of `𝔤` (`[𝔭, 𝔭] ⊆ 𝔨`) and `M` is a trivial `𝔤`-module, then the
group-invariant relative Chevalley–Eilenberg differential `groupD` vanishes identically in every
degree `n` (`\label{thm:br-cdl-cartan-group}`). -/
theorem groupD_eq_zero_of_isSymmetricDecomposition
    (h : IsSymmetricDecomposition 𝔨 𝔭) [LieModule.IsTrivial 𝔤 M]
    (ρL : Representation R G 𝔤) (ρM : Representation R G M)
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆)
    (n : ℕ) (ω : groupCochain R 𝔤 M ρL ρM 𝔨 n) :
    groupD R 𝔤 M ρL ρM 𝔨 hL hM n ω = 0 := by
  apply Subtype.ext
  rw [coe_groupD, ZeroMemClass.coe_zero]
  have h0 := d_eq_zero_of_isSymmetricDecomposition h n
    ⟨ω.1, ((mem_groupCochain_iff R 𝔤 M ρL ρM 𝔨 ω.1).mp ω.2).1⟩
  simpa [coe_d] using congrArg Subtype.val h0

/-- The outgoing differential `d k (k + 1)` vanishes on `groupCochainComplex` for a symmetric
pair with trivial coefficients. -/
theorem groupCochainComplex_d_succ_eq_zero
    (h : IsSymmetricDecomposition 𝔨 𝔭) [LieModule.IsTrivial 𝔤 M]
    (ρL : Representation R G 𝔤) (ρM : Representation R G M)
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆) (k : ℕ) :
    (groupCochainComplex R 𝔤 M ρL ρM 𝔨 hL hM).d k (k + 1) = 0 := by
  have hd0 : groupD R 𝔤 M ρL ρM 𝔨 hL hM k = 0 :=
    LinearMap.ext (groupD_eq_zero_of_isSymmetricDecomposition h ρL ρM hL hM k)
  rw [groupCochainComplex_d_succ, hd0]
  ext
  rfl

/-- The incoming differential `d (prev n) n` vanishes on `groupCochainComplex` for a symmetric
pair with trivial coefficients. -/
theorem groupCochainComplex_d_prev_eq_zero
    (h : IsSymmetricDecomposition 𝔨 𝔭) [LieModule.IsTrivial 𝔤 M]
    (ρL : Representation R G 𝔤) (ρM : Representation R G M)
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆) (n : ℕ) :
    (groupCochainComplex R 𝔤 M ρL ρM 𝔨 hL hM).d ((ComplexShape.up ℕ).prev n) n = 0 := by
  cases n with
  | zero => exact (groupCochainComplex R 𝔤 M ρL ρM 𝔨 hL hM).shape _ _ (by simp)
  | succ m =>
    rw [(ComplexShape.up ℕ).prev_eq' (i := m + 1) (j := m) rfl]
    exact groupCochainComplex_d_succ_eq_zero h ρL ρM hL hM m

/-- **Cartan Cohomology-to-Cochain Isomorphism for Symmetric Pairs**: for a symmetric decomposition
`(𝔨, 𝔭)` and trivial coefficients `M`, `H^n(𝔤, (𝔨, G); M) ≃ₗ[R] C^n(𝔤, (𝔨, G); M)` in every degree
`n` (`\label{thm:br-cdl-cartan-group}`). -/
@[expose] def symmetricGroupCohomologyEquivGroupCochain
    (h : IsSymmetricDecomposition 𝔨 𝔭) [LieModule.IsTrivial 𝔤 M]
    (ρL : Representation R G 𝔤) (ρM : Representation R G M)
    (hL : ∀ g x y, ρL g ⁅x, y⁆ = ⁅ρL g x, ρL g y⁆)
    (hM : ∀ g x m, ρM g ⁅x, m⁆ = ⁅ρL g x, ρM g m⁆) (n : ℕ) :
    groupCohomology R 𝔤 M ρL ρM 𝔨 hL hM n ≃ₗ[R] groupCochain R 𝔤 M ρL ρM 𝔨 n :=
  (((groupCochainComplex R 𝔤 M ρL ρM 𝔨 hL hM).isoHomologyπ ((ComplexShape.up ℕ).prev n) n rfl
      (groupCochainComplex_d_prev_eq_zero h ρL ρM hL hM n)).symm ≪≫
    (groupCochainComplex R 𝔤 M ρL ρM 𝔨 hL hM).iCyclesIso n (n + 1)
      ((ComplexShape.up ℕ).next_eq' rfl)
      (groupCochainComplex_d_succ_eq_zero h ρL ρM hL hM n)).toLinearEquiv

omit [LieRingModule 𝔤 M] [LieModule R 𝔤 M] in
/-- An alternating form vanishing on `𝔨` (by interior product) and on tuples in a complementary
submodule `𝔭` vanishes identically. -/
theorem alternatingMap_eq_zero_of_isCompl_of_forall_mem
    (hcomp : IsCompl 𝔨.toSubmodule 𝔭) {m : ℕ} (f : 𝔤 [⋀^Fin (m + 1)]→ₗ[R] M)
    (hf : ∀ x ∈ 𝔨, f.curryLeft x = 0)
    (hP : ∀ v : Fin (m + 1) → 𝔤, (∀ i, v i ∈ 𝔭) → f v = 0) : f = 0 := by
  have hstep : ∀ s ≤ m + 1, ∀ (v : Fin (m + 1) → 𝔤),
      (∀ i : Fin (m + 1), s ≤ (i : ℕ) → v i ∈ 𝔭) → f v = 0 := by
    intro s hs; induction s with
    | zero => intro v hv; exact hP v fun i ↦ hv i (Nat.zero_le _)
    | succ s ih =>
      intro v hv
      let j : Fin (m + 1) := ⟨s, by omega⟩
      obtain ⟨k, p, hkp, -⟩ := Submodule.existsUnique_add_of_isCompl hcomp (v j)
      have hv_eq : v = Function.update v j ((k : 𝔤) + (p : 𝔤)) := by
        ext i; rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self, hkp]
        · rw [Function.update_of_ne hij]
      have hk : f (Function.update v j (k : 𝔤)) = 0 :=
        AlternatingMap.map_eq_zero_of_curryLeft_eq_zero (hf k k.2)
          (Function.update_self j (k : 𝔤) v)
      have hp : f (Function.update v j (p : 𝔤)) = 0 := by
        refine ih (Nat.le_of_succ_le hs) (Function.update v j (p : 𝔤)) fun i hi ↦ ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]; exact p.2
        · rw [Function.update_of_ne hij]; refine hv i ?_
          have hne : (i : ℕ) ≠ s := fun h ↦ hij (Fin.ext h); omega
      rw [hv_eq, f.map_update_add, hk, hp, zero_add]
  ext v; exact hstep (m + 1) le_rfl v fun i hi ↦ absurd i.isLt (not_lt.mpr hi)

/-- **Restriction Identification `C^q(𝔤, (𝔨, G); M) ≃ₗ[R] Hom_G(Λ^q 𝔭, M)`**: for a symmetric
decomposition `𝔤 = 𝔨 ⊕ 𝔭` preserved by `ρL`, trivial coefficients `M`, and any group action whose
`G`-invariance on `𝔭` implies infinitesimal `𝔨`-invariance, restriction to `𝔭` identifies
`groupCochain R 𝔤 M ρL 1 𝔨 q` with `invAlternatingSubmodule R G 𝔭 M ρP q`
(`\label{thm:br-cdl-cartan-group}`). -/
@[expose] def symmetricGroupCochainEquivInvComplement
    (h : IsSymmetricDecomposition 𝔨 𝔭) [LieModule.IsTrivial 𝔤 M]
    (ρL : Representation R G 𝔤)
    (hK_stab : ∀ g x, x ∈ 𝔨 → ρL g x ∈ 𝔨) (hP_stab : ∀ g x, x ∈ 𝔭 → ρL g x ∈ 𝔭)
    (q : ℕ)
    (hInf : ∀ (η : 𝔭 [⋀^Fin q]→ₗ[R] M),
      (∀ g : G, η.compLinearMap
        (((ρL g).comp 𝔭.subtype).codRestrict 𝔭 fun x ↦ hP_stab g x.1 x.2) = η) →
      ∀ (x : 𝔤) (hx : x ∈ 𝔨) (v : Fin q → 𝔭),
        ∑ r : Fin q, η (Function.update v r ⟨⁅x, (v r).1⁆, h.lie_mem_right hx (v r).2⟩) = 0) :
    groupCochain R 𝔤 M ρL (1 : Representation R G M) 𝔨 q ≃ₗ[R]
      invAlternatingSubmodule R G 𝔭 M
        (fun g ↦ ((ρL g).comp 𝔭.subtype).codRestrict 𝔭 fun x ↦ hP_stab g x.1 x.2) q := by
  let ρP (g : G) : 𝔭 →ₗ[R] 𝔭 :=
    ((ρL g).comp 𝔭.subtype).codRestrict 𝔭 fun x ↦ hP_stab g x.1 x.2
  let eSplit : (𝔨.toSubmodule × 𝔭) ≃ₗ[R] 𝔤 :=
    Submodule.prodEquivOfIsCompl 𝔨.toSubmodule 𝔭 h.isCompl
  let projP : 𝔤 →ₗ[R] 𝔭 := (LinearMap.snd R 𝔨.toSubmodule 𝔭).comp eSplit.symm.toLinearMap
  have hprojP_K : ∀ x ∈ 𝔨, projP x = 0 := fun x hx ↦ by
    have hsplit : eSplit.symm x = (⟨x, hx⟩, 0) :=
      eSplit.injective (by rw [eSplit.apply_symm_apply]; exact (add_zero x).symm)
    change (eSplit.symm x).2 = 0; rw [hsplit]
  have hprojP_P : ∀ p : 𝔭, projP p.1 = p := fun p ↦ by
    have hsplit : eSplit.symm p.1 = (0, p) :=
      eSplit.injective (by rw [eSplit.apply_symm_apply]; exact (zero_add p.1).symm)
    change (eSplit.symm p.1).2 = p; rw [hsplit]
  have hprojP_decomp : ∀ y : 𝔤, ∃ k ∈ 𝔨, y = k + (projP y).1 := fun y ↦ by
    refine ⟨(eSplit.symm y).1.1, (eSplit.symm y).1.2, ?_⟩
    have hy := eSplit.apply_symm_apply y
    exact hy.symm
  have hprojP_lie : ∀ {x : 𝔤} (hx : x ∈ 𝔨) (y : 𝔤),
      projP ⁅x, y⁆ = ⟨⁅x, (projP y).1⁆, h.lie_mem_right hx (projP y).2⟩ := by
    intro x hx y
    obtain ⟨k, hk, hy⟩ := hprojP_decomp y
    conv_lhs => rw [hy]
    rw [lie_add, map_add, hprojP_K _ (𝔨.lie_mem hx hk), zero_add]
    exact hprojP_P ⟨⁅x, (projP y).1⁆, h.lie_mem_right hx (projP y).2⟩
  have hprojP_G : ∀ (g : G) (y : 𝔤), projP (ρL g y) = ρP g (projP y) := by
    intro g y
    obtain ⟨k, hk, hy⟩ := hprojP_decomp y
    conv_lhs => rw [hy]
    rw [map_add, map_add, hprojP_K _ (hK_stab g k hk), zero_add]
    exact hprojP_P (ρP g (projP y))
  exact
    { toFun := fun ω ↦
        ⟨ω.1.compLinearMap 𝔭.subtype, fun g ↦ by
          ext v
          have hg := AlternatingMap.congr_fun
            (((mem_groupCochain_iff R 𝔤 M ρL 1 𝔨 ω.1).mp ω.2).2 g⁻¹) (fun i ↦ (v i).1)
          rw [cochainAction_apply, MonoidHom.one_apply, one_apply_eq_self, inv_inv] at hg
          exact hg⟩
      invFun := fun η ↦
        ⟨η.1.compLinearMap projP, (mem_groupCochain_iff R 𝔤 M ρL 1 𝔨 _).mpr ⟨by
          cases q with
          | zero =>
            rw [mem_cochain_iff, isBasic_zero_iff_apply]; intro x _
            exact LieModule.IsTrivial.trivial x _
          | succ m =>
            rw [mem_cochain_succ_iff]
            refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
            · ext u; rw [AlternatingMap.curryLeft_apply_apply, zero_apply,
                AlternatingMap.compLinearMap_apply]
              exact η.1.map_coord_zero (i := 0) (by simp [hprojP_K x hx])
            · ext v; rw [AlternatingMap.lie_apply, zero_apply,
                LieModule.IsTrivial.trivial, zero_sub, neg_eq_zero]
              have hupd : ∀ r : Fin (m + 1),
                  (η.1.compLinearMap projP) (Function.update v r ⁅x, v r⁆) =
                    η.1 (Function.update (projP ∘ v) r
                      ⟨⁅x, (projP (v r)).1⁆, h.lie_mem_right hx (projP (v r)).2⟩) := fun r ↦ by
                rw [AlternatingMap.compLinearMap_apply]; congr 1; funext i
                by_cases hi : i = r
                · subst hi; simp [hprojP_lie hx]
                · simp [hi]
              simp_rw [hupd]
              exact hInf η.1 η.2 x hx (projP ∘ v),
          fun g ↦ by
            ext v; rw [cochainAction_apply, MonoidHom.one_apply, one_apply_eq_self,
              AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply]
            have hcomp : (fun i ↦ projP (ρL g⁻¹ (v i))) = fun i ↦ ρP g⁻¹ (projP (v i)) :=
              funext fun i ↦ hprojP_G g⁻¹ (v i)
            rw [hcomp]
            exact AlternatingMap.congr_fun (η.2 g⁻¹) (fun i ↦ projP (v i))⟩⟩
      left_inv := fun ω ↦ Subtype.ext <| by
        cases q with
        | zero =>
          ext v; exact congrArg ω.1 (funext fun i ↦ Fin.elim0 i)
        | succ m =>
          have hsub : ω.1 - (ω.1.compLinearMap 𝔭.subtype).compLinearMap projP = 0 := by
            refine alternatingMap_eq_zero_of_isCompl_of_forall_mem h.isCompl _
              (fun x hx ↦ ?_) (fun v hv ↦ ?_)
            · ext u
              have h1 := AlternatingMap.congr_fun
                (((mem_cochain_succ_iff R 𝔤 𝔨 M _).mp
                  ((mem_groupCochain_iff R 𝔤 M ρL 1 𝔨 ω.1).mp ω.2).1).1 x hx) u
              rw [AlternatingMap.curryLeft_apply_apply, sub_apply, zero_apply, sub_eq_zero]
              rw [AlternatingMap.curryLeft_apply_apply, zero_apply] at h1
              rw [h1, AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply]
              exact (ω.1.map_coord_zero (i := 0) (by simp [hprojP_K x hx])).symm
            · rw [sub_apply, AlternatingMap.compLinearMap_apply,
                AlternatingMap.compLinearMap_apply, sub_eq_zero]
              congr 1; funext i
              exact (congrArg Subtype.val (hprojP_P ⟨v i, hv i⟩)).symm
          exact (sub_eq_zero.mp hsub).symm
      right_inv := fun η ↦ Subtype.ext <| AlternatingMap.ext fun v ↦ by
        change η.1 (fun i ↦ projP (v i).1) = η.1 v
        simp only [hprojP_P]
      map_add' := fun _ _ ↦ Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl }

end GeneralSymmetricGroupCohomology

/-! ### 2. Real Pair `(𝔰𝔩_N(ℝ), (𝔰𝔬(N), SO(N)))` and Complex Pair `(𝔰𝔩_N(ℂ), (𝔰𝔲(N), SU(N)))` -/

section RealSpecialLinearCohomology

/-- Real special orthogonal group $\mathrm{SO}(N) = \{k \in M_N(\mathbb{R}) \mid k k^\top = 1,\
\det k = 1\}$ (`\label{def:br-cdl-real-pair}`). -/
@[expose] def RealSO (N : ℕ) : Type :=
  {k : Matrix (Fin N) (Fin N) ℝ // k * kᵀ = 1 ∧ k.det = 1}

/-- Group structure on `RealSO N` induced by matrix multiplication and transposition. -/
scoped instance instGroupRealSO (N : ℕ) : Group (RealSO N) where
  one := ⟨1, by simp, by simp⟩
  mul a b := ⟨a.1 * b.1, by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc a.1 b.1 b.1ᵀ, b.2.1,
      Matrix.mul_one, a.2.1],
    by rw [Matrix.det_mul, a.2.2, b.2.2, mul_one]⟩
  inv a := ⟨a.1ᵀ, by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp a.2.1,
    by rw [Matrix.det_transpose, a.2.2]⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (mul_eq_one_comm.mp a.2.1)

/-- Compact subalgebra $\mathfrak{so}(N) \le \mathfrak{sl}_N(\mathbb{R})$ of skew-symmetric
real matrices (`\label{def:br-cdl-real-pair}`). -/
@[expose] def soSlReal (N : ℕ) : LieSubalgebra ℝ (SpecialLinear.sl (Fin N) ℝ) where
  carrier := {X | X.1ᵀ = -X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X.1 + Y.1)ᵀ = -(X.1 + Y.1)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  smul_mem' c {X} hX := by
    change (c • X.1)ᵀ = -(c • X.1)
    rw [Matrix.transpose_smul, hX, smul_neg]
  lie_mem' {X Y} hX hY := by
    change (X.1 * Y.1 - Y.1 * X.1)ᵀ = -(X.1 * Y.1 - Y.1 * X.1)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX, hY]
    noncomm_ring

/-- Real Cartan complement $\mathfrak{p}_{\mathbb{R}}(N) = \mathrm{Sym}^0_N(\mathbb{R}) \le
\mathfrak{sl}_N(\mathbb{R})$ of symmetric trace-free matrices
(`\label{def:br-cdl-real-pair}`). -/
@[expose] def symmSlReal (N : ℕ) : Submodule ℝ (SpecialLinear.sl (Fin N) ℝ) where
  carrier := {X | X.1ᵀ = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X.1 + Y.1)ᵀ = X.1 + Y.1
    rw [Matrix.transpose_add, hX, hY]
  smul_mem' c {X} hX := by
    change (c • X.1)ᵀ = c • X.1
    rw [Matrix.transpose_smul, hX]

/-- **Cartan Symmetric Decomposition of `𝔰𝔩_N(ℝ)`**: `𝔰𝔩_N(ℝ) = 𝔰𝔬(N) ⊕ Sym⁰_N(ℝ)` with
`[Sym⁰, Sym⁰] ⊆ 𝔰𝔬(N)` and `[𝔰𝔬(N), Sym⁰] ⊆ Sym⁰` (`\label{prop:br-cdl-real-decomp}`). -/
theorem realSl_isSymmetricDecomposition (N : ℕ) :
    IsSymmetricDecomposition (soSlReal N) (symmSlReal N) := by
  refine ⟨⟨?_, fun X hX Y hY ↦ ?_⟩, fun X hX Y hY ↦ ?_⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]; intro X ⟨hK, hP⟩
      rw [Submodule.mem_bot]; apply Subtype.ext; ext i j
      have h1 : X.1 j i = -X.1 i j := congrFun (congrFun hK i) j
      have h2 : X.1 j i = X.1 i j := congrFun (congrFun hP i) j
      change X.1 i j = 0; linarith
    · rw [eq_top_iff]; intro X _
      have hXtr : X.1.trace = 0 := X.2
      have htrK : ((2⁻¹ : ℝ) • (X.1 - X.1ᵀ)).trace = 0 := by
        rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_transpose, sub_self, smul_zero]
      have htrP : ((2⁻¹ : ℝ) • (X.1 + X.1ᵀ)).trace = 0 := by
        rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, hXtr, add_zero, smul_zero]
      let K : SpecialLinear.sl (Fin N) ℝ := ⟨(2⁻¹ : ℝ) • (X.1 - X.1ᵀ), htrK⟩
      let P : SpecialLinear.sl (Fin N) ℝ := ⟨(2⁻¹ : ℝ) • (X.1 + X.1ᵀ), htrP⟩
      have hK : K ∈ (soSlReal N).toSubmodule := by
        change ((2⁻¹ : ℝ) • (X.1 - X.1ᵀ))ᵀ = -((2⁻¹ : ℝ) • (X.1 - X.1ᵀ))
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
          neg_sub]
      have hP : P ∈ symmSlReal N := by
        change ((2⁻¹ : ℝ) • (X.1 + X.1ᵀ))ᵀ = (2⁻¹ : ℝ) • (X.1 + X.1ᵀ)
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hadd : K + P = X := Subtype.ext <| by
        ext i j
        change ((2⁻¹ : ℝ) • (X.1 - X.1ᵀ) + (2⁻¹ : ℝ) • (X.1 + X.1ᵀ)) i j = X.1 i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
          smul_eq_mul]
        ring
      rw [← hadd]
      exact Submodule.add_mem_sup hK hP
  · change (X.1 * Y.1 - Y.1 * X.1)ᵀ = X.1 * Y.1 - Y.1 * X.1
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX, hY]
    noncomm_ring
  · change (X.1 * Y.1 - Y.1 * X.1)ᵀ = -(X.1 * Y.1 - Y.1 * X.1)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX, hY]
    noncomm_ring

/-- Adjoint conjugation representation of `SO(N)` on `𝔰𝔩_N(ℝ)` (`\label{def:br-cdl-real-pair}`). -/
@[expose] def realSOAdjointRep (N : ℕ) :
    Representation ℝ (RealSO N) (SpecialLinear.sl (Fin N) ℝ) where
  toFun k :=
    { toFun := fun X ↦ ⟨k.1 * X.1 * k.1ᵀ, by
        have hk' : k.1ᵀ * k.1 = 1 := mul_eq_one_comm.mp k.2.1
        change (k.1 * X.1 * k.1ᵀ).trace = 0
        rw [Matrix.trace_mul_comm (k.1 * X.1) k.1ᵀ, ← Matrix.mul_assoc, hk', Matrix.one_mul]
        exact X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c X ↦ Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X ↦ Subtype.ext <| by
    change (1 : Matrix (Fin N) (Fin N) ℝ) * X.1 * (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ = X.1
    simp
  map_mul' a b := LinearMap.ext fun X ↦ Subtype.ext <| by
    change (a.1 * b.1) * X.1 * (a.1 * b.1)ᵀ = a.1 * (b.1 * X.1 * b.1ᵀ) * a.1ᵀ
    rw [Matrix.transpose_mul]; noncomm_ring

/-- Adjoint conjugation by `SO(N)` is a Lie algebra automorphism of `𝔰𝔩_N(ℝ)`. -/
theorem realSOAdjointRep_lie (N : ℕ) (k : RealSO N) (X Y : SpecialLinear.sl (Fin N) ℝ) :
    realSOAdjointRep N k ⁅X, Y⁆ = ⁅realSOAdjointRep N k X, realSOAdjointRep N k Y⁆ := by
  apply Subtype.ext
  have hk' : k.1ᵀ * k.1 = 1 := mul_eq_one_comm.mp k.2.1
  change k.1 * (X.1 * Y.1 - Y.1 * X.1) * k.1ᵀ =
    (k.1 * X.1 * k.1ᵀ) * (k.1 * Y.1 * k.1ᵀ) - (k.1 * Y.1 * k.1ᵀ) * (k.1 * X.1 * k.1ᵀ)
  calc k.1 * (X.1 * Y.1 - Y.1 * X.1) * k.1ᵀ
      = k.1 * X.1 * (1 : Matrix (Fin N) (Fin N) ℝ) * Y.1 * k.1ᵀ -
          k.1 * Y.1 * (1 : Matrix (Fin N) (Fin N) ℝ) * X.1 * k.1ᵀ := by noncomm_ring
    _ = k.1 * X.1 * (k.1ᵀ * k.1) * Y.1 * k.1ᵀ -
          k.1 * Y.1 * (k.1ᵀ * k.1) * X.1 * k.1ᵀ := by rw [hk']
    _ = (k.1 * X.1 * k.1ᵀ) * (k.1 * Y.1 * k.1ᵀ) -
          (k.1 * Y.1 * k.1ᵀ) * (k.1 * X.1 * k.1ᵀ) := by noncomm_ring

/-- Compatibility of `realSOAdjointRep` with the trivial `SO(N)`-action on `ℝ`. -/
theorem realSOAdjointRep_triv_compat (N : ℕ) (k : RealSO N)
    (X : SpecialLinear.sl (Fin N) ℝ)
    (m : _root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ) :
    (1 : Representation ℝ (RealSO N)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ)) k ⁅X, m⁆ =
      ⁅realSOAdjointRep N k X, (1 : Representation ℝ (RealSO N) _) k m⁆ := by
  simp [_root_.trivial_lie_zero]

/-- Adjoint conjugation by `SO(N)` stabilizes `𝔰𝔬(N)`. -/
theorem realSOAdjointRep_mem_so (N : ℕ) (k : RealSO N)
    (X : SpecialLinear.sl (Fin N) ℝ) (hX : X ∈ soSlReal N) :
    realSOAdjointRep N k X ∈ soSlReal N := by
  change (k.1 * X.1 * k.1ᵀ)ᵀ = -(k.1 * X.1 * k.1ᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX]
  noncomm_ring

/-- Adjoint conjugation by `SO(N)` stabilizes `Sym⁰_N(ℝ)`. -/
theorem realSOAdjointRep_mem_symm (N : ℕ) (k : RealSO N)
    (X : SpecialLinear.sl (Fin N) ℝ) (hX : X ∈ symmSlReal N) :
    realSOAdjointRep N k X ∈ symmSlReal N := by
  change (k.1 * X.1 * k.1ᵀ)ᵀ = k.1 * X.1 * k.1ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]

/-- Canonical `ℝ`-linear equivalence `symmSlReal N ≃ₗ[ℝ] compactDualCartanSubmodule N`
(`\label{def:br-cdl-real-pair}`). -/
@[expose] def symmSlRealEquivCartan (N : ℕ) :
    symmSlReal N ≃ₗ[ℝ] compactDualCartanSubmodule N where
  toFun P := ⟨P.1.1, P.2, P.1.2⟩
  invFun P := ⟨⟨P.1, P.2.2⟩, P.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Infinitesimal `𝔰𝔬(N)`-Invariance from `SO(N)`-Invariance**: every `SO(N)`-invariant
alternating `q`-form on `compactDualCartanSubmodule N` is annihilated by the Lie derivative of
every `X ∈ soSlReal N` (`\label{prop:br-cdl-real-decomp}`). -/
theorem lieDeriv_so_eq_zero_of_mem_weylInv {N q : ℕ}
    {η : compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ}
    (hη : η ∈ weylUnitaryInvRealSubmodule N q)
    {X : Matrix (Fin N) (Fin N) ℝ} (hX : Xᵀ = -X) (P : Fin q → compactDualCartanSubmodule N) :
    ∑ r : Fin q, η (Function.update P r ⟨X * (P r).1 - (P r).1 * X, by
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX, (P r).2.1]
        noncomm_ring
      · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩) = 0 := by
  let Φ : Matrix (Fin N) (Fin N) ℝ [⋀^Fin q]→ₗ[ℝ] ℝ := η.compLinearMap (symmCartanProj N)
  have hΦ_inv : ∀ (k : Matrix (Fin N) (Fin N) ℝ), k * kᵀ = 1 → k.det = 1 →
      ∀ A : Fin q → Matrix (Fin N) (Fin N) ℝ,
        Φ.toMultilinearMap (fun r ↦ k * A r * kᵀ) = Φ.toMultilinearMap A := fun k hk hdet A ↦ by
    change η (fun r ↦ symmCartanProj N (k * A r * kᵀ)) = η (fun r ↦ symmCartanProj N (A r))
    simp_rw [symmCartanProj_conj_orthog hk]
    exact AlternatingMap.congr_fun (hη k hk hdet) (fun r ↦ symmCartanProj N (A r))
  have hlin_add : ∀ M₁ M₂ (A : Fin q → Matrix (Fin N) (Fin N) ℝ),
      lieDerivMultilin (M₁ + M₂) Φ.toMultilinearMap A =
        lieDerivMultilin M₁ Φ.toMultilinearMap A + lieDerivMultilin M₂ Φ.toMultilinearMap A := by
    intro M₁ M₂ A; rw [lieDerivMultilin_def, lieDerivMultilin_def, lieDerivMultilin_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_mul, mul_add, add_sub_add_comm, Φ.toMultilinearMap.map_update_add]
  have hlin_smul : ∀ (c : ℝ) M₁ (A : Fin q → Matrix (Fin N) (Fin N) ℝ),
      lieDerivMultilin (c • M₁) Φ.toMultilinearMap A =
        c * lieDerivMultilin M₁ Φ.toMultilinearMap A := by
    intro c M₁ A; rw [lieDerivMultilin_def, lieDerivMultilin_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
      Φ.toMultilinearMap.map_update_smul, smul_eq_mul]
    rfl
  have hlin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℝ)
      (A : Fin q → Matrix (Fin N) (Fin N) ℝ),
      lieDerivMultilin (∑ i ∈ s, f i) Φ.toMultilinearMap A =
        ∑ i ∈ s, lieDerivMultilin (f i) Φ.toMultilinearMap A := by
    intro ι s f A; classical
    induction s using Finset.induction_on with
    | empty =>
      rw [lieDerivMultilin_def]; simp only [Finset.sum_empty, zero_mul, mul_zero, sub_self]
      exact Finset.sum_eq_zero fun r _ ↦ Φ.toMultilinearMap.map_coord_zero r
        (Function.update_self r 0 A)
    | insert x₀ s hx₀ ih => rw [Finset.sum_insert hx₀, hlin_add, ih, Finset.sum_insert hx₀]
  have hX_expand : X = ∑ p : Fin N × Fin N,
      ((2⁻¹ : ℝ) * X p.1 p.2) • (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) := by
    ext i j
    rw [Matrix.sum_apply]
    have hsplit : (∑ p : Fin N × Fin N, ((((2⁻¹ : ℝ) * X p.1 p.2) •
        (Matrix.single p.1 p.2 (1 : ℝ) - Matrix.single p.2 p.1 1) :
          Matrix (Fin N) (Fin N) ℝ)) i j) =
        (∑ p : Fin N × Fin N, ((2⁻¹ : ℝ) * X p.1 p.2) * Matrix.single p.1 p.2 (1 : ℝ) i j) -
        (∑ p : Fin N × Fin N, ((2⁻¹ : ℝ) * X p.1 p.2) * Matrix.single p.2 p.1 (1 : ℝ) i j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub]
    rw [hsplit]
    have h1 : (∑ p : Fin N × Fin N, ((2⁻¹ : ℝ) * X p.1 p.2) * Matrix.single p.1 p.2 (1 : ℝ) i j) =
        (2⁻¹ : ℝ) * X i j := by
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp; simp [show ¬ (p.1 = i ∧ p.2 = j) from fun h ↦ hp (Prod.ext h.1 h.2)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    have h2 : (∑ p : Fin N × Fin N, ((2⁻¹ : ℝ) * X p.1 p.2) * Matrix.single p.2 p.1 (1 : ℝ) i j) =
        (2⁻¹ : ℝ) * X j i := by
      rw [Finset.sum_eq_single (j, i)]
      · simp
      · intro p _ hp; simp [show ¬ (p.2 = i ∧ p.1 = j) from fun h ↦ hp (Prod.ext h.2 h.1)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    have hji : X j i = -X i j := congrFun (congrFun hX i) j
    rw [h1, h2, hji]; ring
  have hlie0 : lieDerivMultilin X Φ.toMultilinearMap (fun r ↦ (P r).1) = 0 := by
    rw [hX_expand, hlin_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hlin_smul]
    by_cases hp : p.1 = p.2
    · rw [hp, sub_self]
      have hz : lieDerivMultilin (0 : Matrix (Fin N) (Fin N) ℝ) Φ.toMultilinearMap
          (fun r ↦ (P r).1) = 0 := by
        rw [lieDerivMultilin_def]; simp only [zero_mul, mul_zero, sub_self]
        exact Finset.sum_eq_zero fun r _ ↦ Φ.toMultilinearMap.map_coord_zero r
          (Function.update_self r 0 _)
      rw [hz, mul_zero]
    · rw [lieDerivMultilin_orthog_eq_zero Φ.toMultilinearMap hΦ_inv hp, mul_zero]
  rw [← hlie0, lieDerivMultilin_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change η (Function.update P r _) =
    η (fun s ↦ symmCartanProj N
      (Function.update (fun t ↦ (P t).1) r (X * (P r).1 - (P r).1 * X) s))
  congr 1; funext s
  by_cases hs : s = r
  · subst hs; simp only [Function.update_self]
    exact (symmCartanProj_coe ⟨X * (P s).1 - (P s).1 * X, _⟩).symm
  · simp only [Function.update_of_ne hs, symmCartanProj_coe]

/-- Real relative Lie algebra cohomology $H^q(\mathfrak{sl}_N(\mathbb{R}),
(\mathfrak{so}(N), \mathrm{SO}(N)); \mathbb{R})$ (`\label{def:br-cdl-real-pair}`). -/
@[expose] def realSlRelCohomology (N q : ℕ) : ModuleCat ℝ :=
  groupCohomology ℝ (SpecialLinear.sl (Fin N) ℝ)
    (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ)
    (realSOAdjointRep N) (1 : Representation ℝ (RealSO N) _) (soSlReal N)
    (realSOAdjointRep_lie N) (realSOAdjointRep_triv_compat N) q

/-- The relative Chevalley–Eilenberg differential vanishes identically on
$C^*(\mathfrak{sl}_N(\mathbb{R}), (\mathfrak{so}(N), \mathrm{SO}(N)); \mathbb{R})$
(`\label{thm:br-cdl-real-cohom}`). -/
@[simp] theorem realSl_groupD_eq_zero (N q : ℕ)
    (ω : groupCochain ℝ (SpecialLinear.sl (Fin N) ℝ)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ)
      (realSOAdjointRep N) (1 : Representation ℝ (RealSO N) _) (soSlReal N) q) :
    groupD ℝ (SpecialLinear.sl (Fin N) ℝ)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ)
      (realSOAdjointRep N) (1 : Representation ℝ (RealSO N) _) (soSlReal N)
      (realSOAdjointRep_lie N) (realSOAdjointRep_triv_compat N) q ω = 0 :=
  groupD_eq_zero_of_isSymmetricDecomposition (realSl_isSymmetricDecomposition N)
    (realSOAdjointRep N) 1 (realSOAdjointRep_lie N) (realSOAdjointRep_triv_compat N) q ω

/-- **Cartan Identification for `SL_N(ℝ)`**: for all $N, q \in \mathbb{N}$,
$H^q(\mathfrak{sl}_N(\mathbb{R}), (\mathfrak{so}(N), \mathrm{SO}(N)); \mathbb{R})$
$\simeq_{\mathbb{R}}$
\mathrm{Hom}_{\mathrm{SO}(N)}(\Lambda^q \mathrm{Sym}^0_N(\mathbb{R}), \mathbb{R})$
(`\label{thm:br-cdl-real-cohom}`). -/
@[expose] def realSlRelCohomologyEquivInv (N q : ℕ) :
    realSlRelCohomology N q ≃ₗ[ℝ] weylUnitaryInvRealSubmodule N q := by
  let eTriv := _root_.TrivialLieModule.equiv ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ
  let eCart := symmSlRealEquivCartan N
  let ρP (k : RealSO N) : symmSlReal N →ₗ[ℝ] symmSlReal N :=
    ((realSOAdjointRep N k).comp (symmSlReal N).subtype).codRestrict (symmSlReal N)
      fun x ↦ realSOAdjointRep_mem_symm N k x.1 x.2
  have h1 := symmetricGroupCohomologyEquivGroupCochain (realSl_isSymmetricDecomposition N)
    (realSOAdjointRep N) (1 : Representation ℝ (RealSO N) _)
    (realSOAdjointRep_lie N) (realSOAdjointRep_triv_compat N) q
  have h2 := symmetricGroupCochainEquivInvComplement
    (M := _root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ)
    (realSl_isSymmetricDecomposition N)
    (realSOAdjointRep N) (realSOAdjointRep_mem_so N) (realSOAdjointRep_mem_symm N) q
    (fun η hη X hX v ↦ by
      let η' : compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ :=
        eTriv.toLinearMap.compAlternatingMap (η.compLinearMap eCart.symm.toLinearMap)
      have hη' : η' ∈ weylUnitaryInvRealSubmodule N q := fun k hk hdet ↦ by
        ext P
        have hg := AlternatingMap.congr_fun (hη ⟨k, hk, hdet⟩) (fun r ↦ eCart.symm (P r))
        have hstep : ∀ r, eCart.symm (weylUnitaryConjCartanReal N k hk (P r)) =
            ρP ⟨k, hk, hdet⟩ (eCart.symm (P r)) := fun r ↦ Subtype.ext <| Subtype.ext <|
          weylUnitaryConjCartanReal_apply_coe N k hk (P r)
        simpa [η', AlternatingMap.compLinearMap_apply, hstep] using congrArg eTriv hg
      have h0 := lieDeriv_so_eq_zero_of_mem_weylInv hη' hX (fun r ↦ eCart (v r))
      apply eTriv.injective; rw [map_zero, map_sum, ← h0]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change eTriv (η (Function.update v r _)) =
        eTriv (η (fun s ↦ eCart.symm (Function.update (fun t ↦ eCart (v t)) r _ s)))
      congr 2; funext s; by_cases hs : s = r
      · subst hs; simp only [Function.update_self]; rfl
      · simp [hs])
  let h3 : invAlternatingSubmodule ℝ (RealSO N) (symmSlReal N)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℝ) ℝ) ρP q ≃ₗ[ℝ]
      weylUnitaryInvRealSubmodule N q :=
    { toFun := fun η ↦
        ⟨eTriv.toLinearMap.compAlternatingMap (η.1.compLinearMap eCart.symm.toLinearMap),
          fun k hk hdet ↦ by
            ext P
            have hg := AlternatingMap.congr_fun (η.2 ⟨k, hk, hdet⟩) (fun r ↦ eCart.symm (P r))
            have hstep : ∀ r, eCart.symm (weylUnitaryConjCartanReal N k hk (P r)) =
                ρP ⟨k, hk, hdet⟩ (eCart.symm (P r)) := fun r ↦ Subtype.ext <| Subtype.ext <|
              weylUnitaryConjCartanReal_apply_coe N k hk (P r)
            simpa [AlternatingMap.compLinearMap_apply, hstep] using congrArg eTriv hg⟩
      invFun := fun ω ↦
        ⟨eTriv.symm.toLinearMap.compAlternatingMap (ω.1.compLinearMap eCart.toLinearMap),
          fun k ↦ by
            ext P
            have hg := AlternatingMap.congr_fun (ω.2 k.1 k.2.1 k.2.2) (fun r ↦ eCart (P r))
            have hstep : ∀ r, eCart (ρP k (P r)) =
                weylUnitaryConjCartanReal N k.1 k.2.1 (eCart (P r)) := fun r ↦ Subtype.ext <|
              (weylUnitaryConjCartanReal_apply_coe N k.1 k.2.1 (eCart (P r))).symm
            simpa [AlternatingMap.compLinearMap_apply, hstep] using congrArg eTriv.symm hg⟩
      left_inv := fun η ↦ Subtype.ext <| AlternatingMap.ext fun v ↦ by
        simp [AlternatingMap.compLinearMap_apply]
      right_inv := fun ω ↦ Subtype.ext <| AlternatingMap.ext fun v ↦ by
        simp [AlternatingMap.compLinearMap_apply]
      map_add' := fun _ _ ↦ Subtype.ext <| AlternatingMap.ext fun _ ↦ map_add eTriv _ _
      map_smul' := fun c _ ↦ Subtype.ext <| AlternatingMap.ext fun _ ↦ map_smul eTriv c _ }
  exact h1.trans (h2.trans h3)

/-- **Cartan–Borel Relative Cohomology of `SL_N(ℝ)` in the Stable Range ($q < N$)**:
$H^q(\mathfrak{sl}_N(\mathbb{R}), (\mathfrak{so}(N), \mathrm{SO}(N)); \mathbb{R})$
$\simeq_{\mathbb{R}}$
\Lambda^q(x_5, x_9, \dots, x_{4\lfloor(N-1)/4\rfloor+1})$ (`\label{thm:br-cdl-real-cohom}`). -/
@[expose] def realSlRelCohomologyEquivExterior {N q : ℕ} (hq : q < N) :
    realSlRelCohomology N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (orthogWeightSpace N) q :=
  (realSlRelCohomologyEquivInv N q).trans (orthogInvEquivExterior hq)

/-- **Stable Exterior Model for `SL_N(ℝ)` ($q < N$)**:
$H^q(\mathfrak{sl}_N(\mathbb{R}), (\mathfrak{so}(N), \mathrm{SO}(N)); \mathbb{R})$
$\simeq_{\mathbb{R}}$
\Lambda^q(x_5, x_9, x_{13}, \dots)$ (`\label{thm:br-cdl-real-cohom}`). -/
@[expose] def realSlRelCohomologyEquivStableExterior {N q : ℕ} (hq : q < N) :
    realSlRelCohomology N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ stableRealWeightSpace q :=
  (realSlRelCohomologyEquivInv N q).trans (orthogInvEquivStableExterior hq)

end RealSpecialLinearCohomology

section ComplexSpecialLinearCohomology

/-- **Cartan Symmetric Decomposition of `𝔰𝔩_N(ℂ)`**: `𝔰𝔩_N(ℂ) = 𝔰𝔲(N) ⊕ 𝔭_ℂ(N)`
(`\label{prop:br-cdl-complex-decomp}`). -/
theorem complexSl_isSymmetricDecomposition (N : ℕ) :
    IsSymmetricDecomposition (LieAlgebra.suSl (Fin N))
      (LieAlgebra.slConjInvolution (Fin N)).antiFixedRealSubmodule := by
  rw [LieAlgebra.suSl_def]
  exact (LieAlgebra.slConjInvolution (Fin N)).isSymmetricDecomposition_fixedRealSubalgebra

/-- Adjoint conjugation representation of `SU(N)` on `𝔰𝔩_N(ℂ)` over `ℝ`
(`\label{def:br-cdl-complex-pair}`). -/
@[expose] def complexSUAdjointRep (N : ℕ) :
    Representation ℝ (Matrix.specialUnitaryGroup (Fin N) ℂ) (SpecialLinear.sl (Fin N) ℂ) where
  toFun U :=
    { toFun := fun X ↦ ⟨U.1 * X.1 * U.1ᴴ, by
        have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
        change (U.1 * X.1 * U.1ᴴ).trace = 0
        rw [Matrix.trace_mul_comm (U.1 * X.1) U.1ᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]
        exact X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c X ↦ Subtype.ext (by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]) }
  map_one' := LinearMap.ext fun X ↦ Subtype.ext (by simp)
  map_mul' U V := LinearMap.ext fun X ↦ Subtype.ext <| by
    change (U.1 * V.1) * X.1 * (U.1 * V.1)ᴴ = U.1 * (V.1 * X.1 * V.1ᴴ) * U.1ᴴ
    rw [Matrix.conjTranspose_mul]; noncomm_ring

/-- Adjoint conjugation by `SU(N)` is a Lie algebra automorphism of `𝔰𝔩_N(ℂ)`. -/
theorem complexSUAdjointRep_lie (N : ℕ) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X Y : SpecialLinear.sl (Fin N) ℂ) :
    complexSUAdjointRep N U ⁅X, Y⁆ = ⁅complexSUAdjointRep N U X, complexSUAdjointRep N U Y⁆ := by
  apply Subtype.ext
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  change U.1 * (X.1 * Y.1 - Y.1 * X.1) * U.1ᴴ =
    (U.1 * X.1 * U.1ᴴ) * (U.1 * Y.1 * U.1ᴴ) - (U.1 * Y.1 * U.1ᴴ) * (U.1 * X.1 * U.1ᴴ)
  calc U.1 * (X.1 * Y.1 - Y.1 * X.1) * U.1ᴴ
      = U.1 * X.1 * (1 : Matrix (Fin N) (Fin N) ℂ) * Y.1 * U.1ᴴ -
          U.1 * Y.1 * (1 : Matrix (Fin N) (Fin N) ℂ) * X.1 * U.1ᴴ := by noncomm_ring
    _ = U.1 * X.1 * (U.1ᴴ * U.1) * Y.1 * U.1ᴴ -
          U.1 * Y.1 * (U.1ᴴ * U.1) * X.1 * U.1ᴴ := by rw [hU]
    _ = (U.1 * X.1 * U.1ᴴ) * (U.1 * Y.1 * U.1ᴴ) -
          (U.1 * Y.1 * U.1ᴴ) * (U.1 * X.1 * U.1ᴴ) := by noncomm_ring

/-- Compatibility of `complexSUAdjointRep` with the trivial `SU(N)`-action on `ℝ`. -/
theorem complexSUAdjointRep_triv_compat (N : ℕ) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : SpecialLinear.sl (Fin N) ℂ)
    (m : _root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ) :
    (1 : Representation ℝ (Matrix.specialUnitaryGroup (Fin N) ℂ)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ)) U ⁅X, m⁆ =
      ⁅complexSUAdjointRep N U X, (1 : Representation ℝ _ _) U m⁆ := by
  simp [_root_.trivial_lie_zero]

/-- Adjoint conjugation by `SU(N)` stabilizes `𝔰𝔲(N)`. -/
theorem complexSUAdjointRep_mem_su (N : ℕ) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : SpecialLinear.sl (Fin N) ℂ) (hX : X ∈ LieAlgebra.suSl (Fin N)) :
    complexSUAdjointRep N U X ∈ LieAlgebra.suSl (Fin N) := by
  rw [LieAlgebra.mem_suSl_iff] at hX ⊢
  change (U.1 * X.1 * U.1ᴴ)ᴴ = -(U.1 * X.1 * U.1ᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX]
  noncomm_ring

/-- Adjoint conjugation by `SU(N)` stabilizes the Hermitian Cartan complement in `𝔰𝔩_N(ℂ)`. -/
theorem complexSUAdjointRep_mem_anti (N : ℕ) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : SpecialLinear.sl (Fin N) ℂ)
    (hX : X ∈ (LieAlgebra.slConjInvolution (Fin N)).antiFixedRealSubmodule) :
    complexSUAdjointRep N U X ∈ (LieAlgebra.slConjInvolution (Fin N)).antiFixedRealSubmodule := by
  rw [ConjLieInvolution.mem_antiFixedRealSubmodule_iff] at hX ⊢
  have hXH : X.1ᴴ = X.1 := by
    have h1 := congrArg Subtype.val hX
    rw [LieAlgebra.slConjInvolution_apply_val] at h1
    exact neg_inj.mp h1
  apply Subtype.ext
  rw [LieAlgebra.slConjInvolution_apply_val]
  change -(U.1 * X.1 * U.1ᴴ)ᴴ = -(U.1 * X.1 * U.1ᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hXH,
    Matrix.mul_assoc]

/-- Canonical `ℝ`-linear equivalence between the Cartan complement of `𝔰𝔲(N)` in `𝔰𝔩_N(ℂ)` and
`hermCartanSpace N` (`\label{def:br-cdl-complex-pair}`). -/
@[expose] def complexAntiFixedEquivHermCartan (N : ℕ) :
    (LieAlgebra.slConjInvolution (Fin N)).antiFixedRealSubmodule ≃ₗ[ℝ] hermCartanSpace N where
  toFun P := ⟨P.1.1, ⟨neg_inj.mp (by
    have hP := (ConjLieInvolution.mem_antiFixedRealSubmodule_iff _).mp P.2
    simpa [LieAlgebra.slConjInvolution_apply_val] using congrArg Subtype.val hP), P.1.2⟩⟩
  invFun P := ⟨⟨P.1, P.2.2⟩,
    (ConjLieInvolution.mem_antiFixedRealSubmodule_iff _).mpr <| Subtype.ext <| by
      rw [LieAlgebra.slConjInvolution_apply_val]
      change -P.1ᴴ = -P.1; rw [P.2.1.eq]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Infinitesimal `𝔰𝔲(N)`-Invariance from `SU(N)`-Invariance**: every `SU(N)`-invariant
alternating `q`-form on `hermCartanSpace N` is annihilated by the Lie derivative of every
`M ∈ suSl (Fin N)` (`\label{prop:br-cdl-complex-decomp}`). -/
theorem lieDeriv_su_eq_zero_of_mem_unitaryInv {N q : ℕ}
    {η : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ} (hη : η ∈ unitaryInvSubmodule N q)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : Mᴴ = -M) (P : Fin q → hermCartanSpace N) :
    ∑ r : Fin q, η (Function.update P r ⟨M * (P r).1 - (P r).1 * M, by
      refine ⟨?_, ?_⟩
      · change (M * (P r).1 - (P r).1 * M)ᴴ = M * (P r).1 - (P r).1 * M
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hM, (P r).2.1.eq]
        noncomm_ring
      · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩) = 0 := by
  have h0 := lieDerivMultilin_complexify_eq_zero hη M (fun r ↦ (P r).1)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, Complex.ofReal_sum, ← h0, lieDerivMultilin_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let Q : Fin q → hermCartanSpace N := Function.update P r ⟨M * (P r).1 - (P r).1 * M, by
    refine ⟨?_, ?_⟩
    · change (M * (P r).1 - (P r).1 * M)ᴴ = M * (P r).1 - (P r).1 * M
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hM, (P r).2.1.eq]
      noncomm_ring
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
  have hQ : Function.update (fun s ↦ (P s).1) r (M * (P r).1 - (P r).1 * M) =
      fun s ↦ (Q s).1 := funext fun s ↦ by
    by_cases hs : s = r
    · subst hs; simp [Q]
    · simp [Q, hs]
  rw [hQ]
  exact (complexifyHermForm_coe η Q).symm

/-- Complex relative Lie algebra cohomology $H^q(\mathfrak{sl}_N(\mathbb{C}),
(\mathfrak{su}(N), \mathrm{SU}(N)); \mathbb{R})$ (`\label{def:br-cdl-complex-pair}`). -/
@[expose] def complexSlRelCohomology (N q : ℕ) : ModuleCat ℝ :=
  groupCohomology ℝ (SpecialLinear.sl (Fin N) ℂ)
    (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ)
    (complexSUAdjointRep N) (1 : Representation ℝ (Matrix.specialUnitaryGroup (Fin N) ℂ) _)
    (LieAlgebra.suSl (Fin N))
    (complexSUAdjointRep_lie N) (complexSUAdjointRep_triv_compat N) q

/-- The relative Chevalley–Eilenberg differential vanishes identically on
$C^*(\mathfrak{sl}_N(\mathbb{C}), (\mathfrak{su}(N), \mathrm{SU}(N)); \mathbb{R})$
(`\label{thm:br-cdl-complex-cohom}`). -/
@[simp] theorem complexSl_groupD_eq_zero (N q : ℕ)
    (ω : groupCochain ℝ (SpecialLinear.sl (Fin N) ℂ)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ)
      (complexSUAdjointRep N) (1 : Representation ℝ _ _) (LieAlgebra.suSl (Fin N)) q) :
    groupD ℝ (SpecialLinear.sl (Fin N) ℂ)
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ)
      (complexSUAdjointRep N) (1 : Representation ℝ _ _) (LieAlgebra.suSl (Fin N))
      (complexSUAdjointRep_lie N) (complexSUAdjointRep_triv_compat N) q ω = 0 :=
  groupD_eq_zero_of_isSymmetricDecomposition (complexSl_isSymmetricDecomposition N)
    (complexSUAdjointRep N) 1 (complexSUAdjointRep_lie N) (complexSUAdjointRep_triv_compat N) q ω

/-- **Cartan Identification for `SL_N(ℂ)`**: for all $N, q \in \mathbb{N}$,
$H^q(\mathfrak{sl}_N(\mathbb{C}), (\mathfrak{su}(N), \mathrm{SU}(N)); \mathbb{R})
\simeq_{\mathbb{R}} \mathrm{Hom}_{\mathrm{SU}(N)}(\Lambda^q \mathfrak{p}_{\mathbb{C}}(N),
\mathbb{R})$ (`\label{thm:br-cdl-complex-cohom}`). -/
@[expose] def complexSlRelCohomologyEquivInv (N q : ℕ) :
    complexSlRelCohomology N q ≃ₗ[ℝ] unitaryInvSubmodule N q := by
  let eTriv := _root_.TrivialLieModule.equiv ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ
  let eHerm := complexAntiFixedEquivHermCartan N
  let P_sub := (LieAlgebra.slConjInvolution (Fin N)).antiFixedRealSubmodule
  let ρP (U : Matrix.specialUnitaryGroup (Fin N) ℂ) : P_sub →ₗ[ℝ] P_sub :=
    ((complexSUAdjointRep N U).comp P_sub.subtype).codRestrict P_sub
      fun x ↦ complexSUAdjointRep_mem_anti N U x.1 x.2
  have h1 := symmetricGroupCohomologyEquivGroupCochain (complexSl_isSymmetricDecomposition N)
    (complexSUAdjointRep N) (1 : Representation ℝ _ _)
    (complexSUAdjointRep_lie N) (complexSUAdjointRep_triv_compat N) q
  have h2 := symmetricGroupCochainEquivInvComplement
    (M := _root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ)
    (complexSl_isSymmetricDecomposition N)
    (complexSUAdjointRep N) (complexSUAdjointRep_mem_su N) (complexSUAdjointRep_mem_anti N) q
    (fun η hη M hM v ↦ by
      let η' : hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ :=
        eTriv.toLinearMap.compAlternatingMap (η.compLinearMap eHerm.symm.toLinearMap)
      have hη' : η' ∈ unitaryInvSubmodule N q := fun U ↦ by
        ext P
        have hg := AlternatingMap.congr_fun (hη U) (fun r ↦ eHerm.symm (P r))
        have hstep : ∀ r, eHerm.symm (unitaryCartanConj U (P r)) =
            ρP U (eHerm.symm (P r)) := fun r ↦ Subtype.ext <| Subtype.ext <|
          coe_unitaryCartanConj U (P r)
        simpa [η', AlternatingMap.compLinearMap_apply, hstep] using congrArg eTriv hg
      have hMH : M.1ᴴ = -M.1 := LieAlgebra.mem_suSl_iff.mp hM
      have h0 := lieDeriv_su_eq_zero_of_mem_unitaryInv hη' hMH (fun r ↦ eHerm (v r))
      apply eTriv.injective; rw [map_zero, map_sum, ← h0]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change eTriv (η (Function.update v r _)) =
        eTriv (η (fun s ↦ eHerm.symm (Function.update (fun t ↦ eHerm (v t)) r _ s)))
      congr 2; funext s; by_cases hs : s = r
      · subst hs; simp only [Function.update_self]; rfl
      · simp [hs])
  let h3 : invAlternatingSubmodule ℝ (Matrix.specialUnitaryGroup (Fin N) ℂ) P_sub
      (_root_.TrivialLieModule ℝ (SpecialLinear.sl (Fin N) ℂ) ℝ) ρP q ≃ₗ[ℝ]
      unitaryInvSubmodule N q :=
    { toFun := fun η ↦
        ⟨eTriv.toLinearMap.compAlternatingMap (η.1.compLinearMap eHerm.symm.toLinearMap),
          fun U ↦ by
            ext P
            have hg := AlternatingMap.congr_fun (η.2 U) (fun r ↦ eHerm.symm (P r))
            have hstep : ∀ r, eHerm.symm (unitaryCartanConj U (P r)) =
                ρP U (eHerm.symm (P r)) := fun r ↦ Subtype.ext <| Subtype.ext <|
              coe_unitaryCartanConj U (P r)
            simpa [AlternatingMap.compLinearMap_apply, hstep] using congrArg eTriv hg⟩
      invFun := fun ω ↦
        ⟨eTriv.symm.toLinearMap.compAlternatingMap (ω.1.compLinearMap eHerm.toLinearMap),
          fun U ↦ by
            ext P
            have hg := AlternatingMap.congr_fun (ω.2 U) (fun r ↦ eHerm (P r))
            have hstep : ∀ r, eHerm (ρP U (P r)) =
                unitaryCartanConj U (eHerm (P r)) := fun r ↦ Subtype.ext <|
              (coe_unitaryCartanConj U (eHerm (P r))).symm
            simpa [AlternatingMap.compLinearMap_apply, hstep] using congrArg eTriv.symm hg⟩
      left_inv := fun η ↦ Subtype.ext <| AlternatingMap.ext fun v ↦ by
        simp [AlternatingMap.compLinearMap_apply]
      right_inv := fun ω ↦ Subtype.ext <| AlternatingMap.ext fun v ↦ by
        simp [AlternatingMap.compLinearMap_apply]
      map_add' := fun _ _ ↦ Subtype.ext <| AlternatingMap.ext fun _ ↦ map_add eTriv _ _
      map_smul' := fun c _ ↦ Subtype.ext <| AlternatingMap.ext fun _ ↦ map_smul eTriv c _ }
  exact h1.trans (h2.trans h3)

/-- Compact-dual identification $H^q(\mathfrak{sl}_N(\mathbb{C}), (\mathfrak{su}(N),
\mathrm{SU}(N)); \mathbb{R}) \simeq_{\mathbb{R}} \mathrm{Hom}_{\mathrm{SU}(N)}(\Lambda^q
\mathfrak{su}(N), \mathbb{R})$ (`\label{thm:br-cdl-complex-cohom}`). -/
@[expose] def complexSlRelCohomologyEquivSuInv (N q : ℕ) :
    complexSlRelCohomology N q ≃ₗ[ℝ] suInvSubmodule N q :=
  (complexSlRelCohomologyEquivInv N q).trans (unitaryInvEquivSuInv N q)

/-- **Cartan–Koszul–Chevalley Relative Cohomology of `SL_N(ℂ)` ($q < N$)**:
$H^q(\mathfrak{sl}_N(\mathbb{C}), (\mathfrak{su}(N), \mathrm{SU}(N)); \mathbb{R})
\simeq_{\mathbb{R}} \Lambda^q(x_3, x_5, \dots, x_{2N-1})$
(`\label{thm:br-cdl-complex-cohom}`). -/
@[expose] def complexSlRelCohomologyEquivExterior {N q : ℕ} (hq : q < N) :
    complexSlRelCohomology N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (unitaryWeightSpace N) q :=
  (complexSlRelCohomologyEquivInv N q).trans (unitaryInvEquivExterior hq)

/-- **Stable Exterior Model for `SL_N(ℂ)` ($q < N$)**:
$H^q(\mathfrak{sl}_N(\mathbb{C}), (\mathfrak{su}(N), \mathrm{SU}(N)); \mathbb{R})
\simeq_{\mathbb{R}} \Lambda^q(x_3, x_5, x_7, \dots)$
(`\label{thm:br-cdl-complex-cohom}`). -/
@[expose] def complexSlRelCohomologyEquivStableExterior {N q : ℕ} (hq : q < N) :
    complexSlRelCohomology N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ stableComplexWeightSpace q :=
  (complexSlRelCohomologyEquivInv N q).trans (unitaryInvEquivStableExterior hq)

end ComplexSpecialLinearCohomology

end PaperLib.Algebra.KTheory.BorelRegulator.SymmetricGroupCohomology
