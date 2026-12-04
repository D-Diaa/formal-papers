module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.SemidirectCocycle
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Exact

/-!
# Amalgamated Group Cohomology, Mayer–Vietoris Sequences, and the Abstract Ihara Kernel Theorem

Under standard Lean axioms, building on `SemidirectCocycle`, this module establishes the full
degree-0 and degree-1 Mayer–Vietoris exact sequence for amalgamated free products
(`Monoid.PushoutI`), the subgroup-generation restriction-pair kernel theorem, the abstract Ihara
degeneracy-sum kernel isomorphism, and Hecke-algebra localization injectivity, together with
unconditional witnesses on `ℤ * ℤ`, `SL₂(ℤ)` (`ℤ/4ℤ *_{ℤ/2ℤ} ℤ/6ℤ`), and `PSL₂(ℤ)` (`ℤ/2ℤ * ℤ/3ℤ`)
and sharp counterexamples demonstrating necessity of the invariant-sum hypothesis.

## Canonical references

- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics (Chapter II, §2.8: Cohomology of
  amalgamated products).
- K. S. Brown (1982), *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer
  (Chapter II, §7: Mayer–Vietoris sequences for amalgams).
- K. A. Ribet (1990), *On modular representations of Gal(Q̄/Q) arising from modular forms*,
  Invent. Math. 100, 431–476.
-/

@[expose] public section

namespace ModularityLifting.IharaCongruence.AmalgamatedCohomology

open ModularityLifting.IharaCongruence.SemidirectCocycle

/-! ### 1. Full 6-Term Mayer–Vietoris Exact Sequence for `Monoid.PushoutI φ` -/

section MayerVietorisMaps

/-- Diagonal restriction `M^Γ →ₗ[k] M^{G₀} × M^{G₁}` in the Mayer–Vietoris sequence. -/
def mvInvariantsDiag {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)] :
    InvariantsH0 k (Monoid.PushoutI φ) M →ₗ[k]
      InvariantsH0 k (G false) M × InvariantsH0 k (G true) M :=
  LinearMap.prod
    (resInvariantsH0 (Monoid.PushoutI.of (φ := φ) false))
    (resInvariantsH0 (Monoid.PushoutI.of (φ := φ) true))

@[simp]
theorem coe_mvInvariantsDiag_fst {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)]
    (m : InvariantsH0 k (Monoid.PushoutI φ) M) :
    ((mvInvariantsDiag φ m).1 : M) = m.1 :=
  rfl

@[simp]
theorem coe_mvInvariantsDiag_snd {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)]
    (m : InvariantsH0 k (Monoid.PushoutI φ) M) :
    ((mvInvariantsDiag φ m).2 : M) = m.1 :=
  rfl

theorem mvInvariantsDiag_injective
    {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)] :
    Function.Injective (mvInvariantsDiag (k := k) (M := M) φ) := by
  intro m₁ m₂ h
  ext
  exact congrArg (fun p => (p.1 : M)) h

/-- Difference restriction `M^{G₀} × M^{G₁} →ₗ[k] M^{H₀}`, `(m₀, m₁) ↦ m₀ - m₁`, in the
Mayer–Vietoris sequence. -/
def mvInvariantsDiff {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [∀ b, CompatibleAction M (φ b)] :
    InvariantsH0 k (G false) M × InvariantsH0 k (G true) M →ₗ[k]
      InvariantsH0 k H₀ M :=
  (resInvariantsH0 (φ false)).coprod (-resInvariantsH0 (φ true))

@[simp]
theorem coe_mvInvariantsDiff_apply {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [∀ b, CompatibleAction M (φ b)]
    (p : InvariantsH0 k (G false) M × InvariantsH0 k (G true) M) :
    (mvInvariantsDiff φ p : M) = (p.1 : M) - (p.2 : M) := by
  simp only [mvInvariantsDiff, LinearMap.coprod_apply, LinearMap.neg_apply, Submodule.coe_add,
    Submodule.coe_neg, coe_resInvariantsH0, sub_eq_add_neg]

theorem connectingCocycle_agree {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [∀ b, CompatibleAction M (φ b)] (m : InvariantsH0 k H₀ M) :
    resCocycle (φ false) (coboundaryOf k (G false) M m.1) =
      resCocycle (φ true) (0 : OneCocycle k (G true) M) := by
  ext h
  simp only [resCocycle_coboundaryOf, coboundaryOf_apply, m.2 h, sub_self, resCocycle_apply,
    OneCocycle.zero_apply]

/-- Restriction pair `H¹(Γ, M) →ₗ[k] H¹(G₀, M) × H¹(G₁, M)` in the Mayer–Vietoris sequence. -/
def mvResPairH1 {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)] :
    CohomologyH1 k (Monoid.PushoutI φ) M →ₗ[k]
      CohomologyH1 k (G false) M × CohomologyH1 k (G true) M :=
  LinearMap.prod
    (resH1 (Monoid.PushoutI.of (φ := φ) false))
    (resH1 (Monoid.PushoutI.of (φ := φ) true))

@[simp]
theorem mvResPairH1_apply {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
    [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)]
    (z : CohomologyH1 k (Monoid.PushoutI φ) M) :
    mvResPairH1 φ z =
      (resH1 (Monoid.PushoutI.of (φ := φ) false) z,
        resH1 (Monoid.PushoutI.of (φ := φ) true) z) :=
  rfl

/-- Difference restriction `H¹(G₀, M) × H¹(G₁, M) →ₗ[k] H¹(H₀, M)` in the Mayer–Vietoris
sequence. -/
def mvResDiffH1 {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [∀ b, CompatibleAction M (φ b)] :
    CohomologyH1 k (G false) M × CohomologyH1 k (G true) M →ₗ[k]
      CohomologyH1 k H₀ M :=
  (resH1 (φ false)).coprod (-resH1 (φ true))

@[simp]
theorem mvResDiffH1_apply {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
    [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
    [∀ b, CompatibleAction M (φ b)]
    (p : CohomologyH1 k (G false) M × CohomologyH1 k (G true) M) :
    mvResDiffH1 φ p = resH1 (φ false) p.1 - resH1 (φ true) p.2 := by
  simp only [mvResDiffH1, LinearMap.coprod_apply, LinearMap.neg_apply, sub_eq_add_neg]

end MayerVietorisMaps

section MayerVietorisExactness

variable {k H₀ M : Type*} {G : Bool → Type*} [CommRing k] [Group H₀] [∀ b, Group (G b)]
  (φ : ∀ b : Bool, H₀ →* G b) [AddCommGroup M] [Module k M]
  [DistribMulAction H₀ M] [SMulCommClass H₀ k M]
  [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) k M]
  [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) k M]
  [∀ b, CompatibleAction M (Monoid.PushoutI.of (φ := φ) b)]
  [∀ b, CompatibleAction M (φ b)]

/-- Explicit glued 1-cocycle representing the Mayer–Vietoris connecting homomorphism on
`m ∈ M^{H₀}`, restricting to `g₀ ↦ g₀ • m - m` on `G false` and `0` on `G true`. -/
noncomputable def connectingCocycle (m : InvariantsH0 k H₀ M) :
    OneCocycle k (Monoid.PushoutI φ) M :=
  (amalgam_cocycle_glue (coboundaryOf k (G false) M m.1) 0 (connectingCocycle_agree φ m)).choose

@[simp]
theorem resCocycle_of_false_connectingCocycle (m : InvariantsH0 k H₀ M) :
    resCocycle (Monoid.PushoutI.of (φ := φ) false) (connectingCocycle φ m) =
      coboundaryOf k (G false) M m.1 :=
  (amalgam_cocycle_glue (coboundaryOf k (G false) M m.1) 0
    (connectingCocycle_agree φ m)).choose_spec.1.1

@[simp]
theorem resCocycle_of_true_connectingCocycle (m : InvariantsH0 k H₀ M) :
    resCocycle (Monoid.PushoutI.of (φ := φ) true) (connectingCocycle φ m) = 0 :=
  (amalgam_cocycle_glue (coboundaryOf k (G false) M m.1) 0
    (connectingCocycle_agree φ m)).choose_spec.1.2

theorem connectingCocycle_eq_of_res (m : InvariantsH0 k H₀ M)
    (c : OneCocycle k (Monoid.PushoutI φ) M)
    (h₀ : resCocycle (Monoid.PushoutI.of (φ := φ) false) c = coboundaryOf k (G false) M m.1)
    (h₁ : resCocycle (Monoid.PushoutI.of (φ := φ) true) c = 0) :
    c = connectingCocycle φ m :=
  (amalgam_cocycle_glue (coboundaryOf k (G false) M m.1) 0
    (connectingCocycle_agree φ m)).choose_spec.2 c ⟨h₀, h₁⟩

/-- The Mayer–Vietoris connecting boundary homomorphism `∂ : M^{H₀} →ₗ[k] H¹(Γ, M)`. -/
noncomputable def connectingH0ToH1 :
    InvariantsH0 k H₀ M →ₗ[k] CohomologyH1 k (Monoid.PushoutI φ) M where
  toFun m := mkH1 (connectingCocycle φ m)
  map_add' m₁ m₂ := by
    rw [← map_add]
    congr 1
    symm
    refine connectingCocycle_eq_of_res φ (m₁ + m₂)
      (connectingCocycle φ m₁ + connectingCocycle φ m₂) ?_ ?_
    · rw [map_add, resCocycle_of_false_connectingCocycle, resCocycle_of_false_connectingCocycle,
        ← map_add]
      rfl
    · rw [map_add, resCocycle_of_true_connectingCocycle, resCocycle_of_true_connectingCocycle,
        add_zero]
  map_smul' r m := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    symm
    refine connectingCocycle_eq_of_res φ (r • m) (r • connectingCocycle φ m) ?_ ?_
    · rw [map_smul, resCocycle_of_false_connectingCocycle, ← map_smul]
      rfl
    · rw [map_smul, resCocycle_of_true_connectingCocycle, smul_zero]

@[simp]
theorem connectingH0ToH1_apply (m : InvariantsH0 k H₀ M) :
    connectingH0ToH1 φ m = mkH1 (connectingCocycle φ m) :=
  rfl

theorem exact_mvInvariantsDiag_mvInvariantsDiff :
    Function.Exact
      (mvInvariantsDiag (k := k) (M := M) φ)
      (mvInvariantsDiff (k := k) (M := M) φ) := by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · ext m
    simp only [Function.comp_apply, Pi.zero_apply, coe_mvInvariantsDiff_apply,
      coe_mvInvariantsDiag_fst, coe_mvInvariantsDiag_snd, sub_self, ZeroMemClass.coe_zero]
  · rintro ⟨m₀, m₁⟩ hdiff
    have heq : m₀.1 = m₁.1 := by
      have hval := congrArg Subtype.val hdiff
      rw [coe_mvInvariantsDiff_apply, ZeroMemClass.coe_zero] at hval
      exact sub_eq_zero.mp hval
    have hinv : m₀.1 ∈ InvariantsH0 k (Monoid.PushoutI φ) M := by
      rw [mem_invariantsH0_iff]
      intro γ
      refine Monoid.PushoutI.induction_on (motive := fun γ => γ • m₀.1 = m₀.1) γ ?_ ?_ ?_
      · intro b g
        cases b
        · rw [CompatibleAction.map_smul_compat (f := Monoid.PushoutI.of (φ := φ) false)]
          exact m₀.2 g
        · rw [CompatibleAction.map_smul_compat (f := Monoid.PushoutI.of (φ := φ) true), heq]
          exact m₁.2 g
      · intro h
        have hbase := compatibleAction_pushoutBase (M := M) φ
        rw [hbase.map_smul_compat, ← CompatibleAction.map_smul_compat (f := φ false)]
        exact m₀.2 (φ false h)
      · intro x y ihx ihy
        rw [mul_smul, ihy, ihx]
    refine ⟨⟨m₀.1, hinv⟩, ?_⟩
    ext
    · rfl
    · exact heq

theorem exact_mvInvariantsDiff_connectingH0ToH1 :
    Function.Exact
      (mvInvariantsDiff (k := k) (M := M) φ)
      (connectingH0ToH1 (k := k) (M := M) φ) := by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · ext ⟨m₀, m₁⟩
    change connectingH0ToH1 φ (mvInvariantsDiff φ (m₀, m₁)) = 0
    rw [connectingH0ToH1_apply]
    have hcob :
        coboundaryOf k (Monoid.PushoutI φ) M (-m₁.1) =
          connectingCocycle φ (mvInvariantsDiff φ (m₀, m₁)) := by
      refine connectingCocycle_eq_of_res φ (mvInvariantsDiff φ (m₀, m₁))
        (coboundaryOf k (Monoid.PushoutI φ) M (-m₁.1)) ?_ ?_
      · ext g₀
        simp only [resCocycle_coboundaryOf, coboundaryOf_apply, smul_neg,
          coe_mvInvariantsDiff_apply, smul_sub, m₀.2 g₀]
        abel
      · ext g₁
        simp only [resCocycle_coboundaryOf, coboundaryOf_apply, smul_neg, m₁.2 g₁,
          OneCocycle.zero_apply]
        abel
    rw [← hcob, mkH1_coboundaryOf]
  · intro m hm
    rw [connectingH0ToH1_apply, mkH1_eq_zero_iff, mem_oneCoboundary_iff] at hm
    obtain ⟨x, hx⟩ := hm
    have hx₁ : -x ∈ InvariantsH0 k (G true) M := by
      rw [mem_invariantsH0_iff]
      intro g₁
      have hval := congrArg (fun c => c g₁)
        (congrArg (resCocycle (Monoid.PushoutI.of (φ := φ) true)) hx)
      simp only [resCocycle_coboundaryOf, coboundaryOf_apply,
        resCocycle_of_true_connectingCocycle, OneCocycle.zero_apply] at hval
      rw [smul_neg, sub_eq_zero.mp hval]
    have hx₀ : m.1 - x ∈ InvariantsH0 k (G false) M := by
      rw [mem_invariantsH0_iff]
      intro g₀
      have hval := congrArg (fun c => c g₀)
        (congrArg (resCocycle (Monoid.PushoutI.of (φ := φ) false)) hx)
      simp only [resCocycle_coboundaryOf, coboundaryOf_apply,
        resCocycle_of_false_connectingCocycle] at hval
      rw [smul_sub]
      exact sub_eq_zero.mp (by
        calc
          g₀ • m.1 - g₀ • x - (m.1 - x) = (g₀ • m.1 - m.1) - (g₀ • x - x) := by abel
          _ = 0 := sub_eq_zero.mpr hval.symm)
    refine ⟨(⟨m.1 - x, hx₀⟩, ⟨-x, hx₁⟩), ?_⟩
    ext
    rw [coe_mvInvariantsDiff_apply]
    change m.1 - x - -x = m.1
    abel

theorem exact_connectingH0ToH1_mvResPairH1 :
    Function.Exact
      (connectingH0ToH1 (k := k) (M := M) φ)
      (mvResPairH1 (k := k) (M := M) φ) := by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · ext m
    · change resH1 (Monoid.PushoutI.of false) (mkH1 (connectingCocycle φ m)) = 0
      rw [resH1_mkH1, resCocycle_of_false_connectingCocycle, mkH1_coboundaryOf]
    · change resH1 (Monoid.PushoutI.of true) (mkH1 (connectingCocycle φ m)) = 0
      rw [resH1_mkH1, resCocycle_of_true_connectingCocycle, map_zero]
  · intro z hz
    obtain ⟨c, rfl⟩ := mkH1_surjective z
    have hz₀ : resH1 (Monoid.PushoutI.of (φ := φ) false) (mkH1 c) = 0 := congrArg Prod.fst hz
    have hz₁ : resH1 (Monoid.PushoutI.of (φ := φ) true) (mkH1 c) = 0 := congrArg Prod.snd hz
    rw [resH1_mkH1, mkH1_eq_zero_iff, mem_oneCoboundary_iff] at hz₀ hz₁
    obtain ⟨x₀, hx₀⟩ := hz₀
    obtain ⟨x₁, hx₁⟩ := hz₁
    let c' : OneCocycle k (Monoid.PushoutI φ) M :=
      c - coboundaryOf k (Monoid.PushoutI φ) M x₁
    have hc'₀ :
        resCocycle (Monoid.PushoutI.of (φ := φ) false) c' =
          coboundaryOf k (G false) M (x₀ - x₁) := by
      rw [map_sub, ← hx₀, resCocycle_coboundaryOf, ← map_sub]
    have hc'₁ : resCocycle (Monoid.PushoutI.of (φ := φ) true) c' = 0 := by
      rw [map_sub, ← hx₁, resCocycle_coboundaryOf, sub_self]
    have hinv : x₀ - x₁ ∈ InvariantsH0 k H₀ M := by
      rw [mem_invariantsH0_iff]
      intro h
      have hEq :
          c' (Monoid.PushoutI.of false (φ false h)) =
            c' (Monoid.PushoutI.of true (φ true h)) := by
        rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]
      have hL := congrArg (fun d => d (φ false h)) hc'₀
      have hR := congrArg (fun d => d (φ true h)) hc'₁
      simp only [resCocycle_apply, coboundaryOf_apply,
        CompatibleAction.map_smul_compat (f := φ false), OneCocycle.zero_apply] at hL hR
      exact sub_eq_zero.mp (hL.symm.trans (hEq.trans hR))
    refine ⟨⟨x₀ - x₁, hinv⟩, ?_⟩
    rw [connectingH0ToH1_apply, ← connectingCocycle_eq_of_res φ ⟨x₀ - x₁, hinv⟩ c' hc'₀ hc'₁]
    simp only [c', map_sub, mkH1_coboundaryOf, sub_zero]

theorem exact_mvResPairH1_mvResDiffH1 :
    Function.Exact
      (mvResPairH1 (k := k) (M := M) φ)
      (mvResDiffH1 (k := k) (M := M) φ) := by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · ext z
    obtain ⟨c, rfl⟩ := mkH1_surjective z
    rw [Function.comp_apply, Pi.zero_apply, mvResPairH1_apply, mvResDiffH1_apply, resH1_mkH1,
      resH1_mkH1, resH1_mkH1, resH1_mkH1]
    have hEq :
        resCocycle (φ false) (resCocycle (Monoid.PushoutI.of (φ := φ) false) c) =
          resCocycle (φ true) (resCocycle (Monoid.PushoutI.of (φ := φ) true) c) := by
      ext h
      simp only [resCocycle_apply, Monoid.PushoutI.of_apply_eq_base]
    rw [hEq, sub_self]
  · rintro ⟨z₀, z₁⟩ hdiff
    obtain ⟨c₀, rfl⟩ := mkH1_surjective z₀
    obtain ⟨c₁, rfl⟩ := mkH1_surjective z₁
    rw [mvResDiffH1_apply, resH1_mkH1, resH1_mkH1, ← map_sub, mkH1_eq_zero_iff,
      mem_oneCoboundary_iff] at hdiff
    obtain ⟨x, hx⟩ := hdiff
    let c₀' : OneCocycle k (G false) M := c₀ - coboundaryOf k (G false) M x
    have hagree : resCocycle (φ false) c₀' = resCocycle (φ true) c₁ := by
      rw [map_sub, resCocycle_coboundaryOf, hx]
      abel
    obtain ⟨c, ⟨hc₀, hc₁⟩, _⟩ := amalgam_cocycle_glue c₀' c₁ hagree
    refine ⟨mkH1 c, ?_⟩
    ext1
    · change resH1 (Monoid.PushoutI.of false) (mkH1 c) = mkH1 c₀
      rw [resH1_mkH1, hc₀]
      simp only [c₀', map_sub, mkH1_coboundaryOf, sub_zero]
    · change resH1 (Monoid.PushoutI.of true) (mkH1 c) = mkH1 c₁
      rw [resH1_mkH1, hc₁]

/-- **Full 6-Term Mayer–Vietoris Exact Sequence for `Monoid.PushoutI φ`**:
`0 → M^Γ → M^{G₀} × M^{G₁} → M^{H₀} --∂--> H¹(Γ, M) → H¹(G₀, M) × H¹(G₁, M) → H¹(H₀, M)`
is exact at every term. -/
theorem mayer_vietoris_amalgam_exact :
    Function.Injective (mvInvariantsDiag (k := k) (M := M) φ) ∧
      Function.Exact
        (mvInvariantsDiag (k := k) (M := M) φ)
        (mvInvariantsDiff (k := k) (M := M) φ) ∧
      Function.Exact
        (mvInvariantsDiff (k := k) (M := M) φ)
        (connectingH0ToH1 (k := k) (M := M) φ) ∧
      Function.Exact
        (connectingH0ToH1 (k := k) (M := M) φ)
        (mvResPairH1 (k := k) (M := M) φ) ∧
      Function.Exact
        (mvResPairH1 (k := k) (M := M) φ)
        (mvResDiffH1 (k := k) (M := M) φ) :=
  ⟨mvInvariantsDiag_injective φ,
    exact_mvInvariantsDiag_mvInvariantsDiff φ,
    exact_mvInvariantsDiff_connectingH0ToH1 φ,
    exact_connectingH0ToH1_mvResPairH1 φ,
    exact_mvResPairH1_mvResDiffH1 φ⟩

end MayerVietorisExactness

/-! ### 2. Subgroup Generation, Abstract Ihara Degeneracy Kernel, and Hecke Localization -/

section SubgroupAndIhara

variable {k Δ M : Type*} [CommRing k] [Group Δ] [AddCommGroup M]
  [Module k M] [DistribMulAction Δ M] [SMulCommClass Δ k M]

theorem cocycle_eq_zero_of_res_sup_eq_top {H₁ H₂ : Subgroup Δ} (hgen : H₁ ⊔ H₂ = ⊤)
    (c : OneCocycle k Δ M)
    (h₁ : resCocycle H₁.subtype c = 0) (h₂ : resCocycle H₂.subtype c = 0) :
    c = 0 := by
  have hle₁ : H₁ ≤ c.kerSubgroup := by
    intro g hg
    rw [OneCocycle.mem_kerSubgroup_iff]
    exact congrArg (fun d : OneCocycle k H₁ M => d ⟨g, hg⟩) h₁
  have hle₂ : H₂ ≤ c.kerSubgroup := by
    intro g hg
    rw [OneCocycle.mem_kerSubgroup_iff]
    exact congrArg (fun d : OneCocycle k H₂ M => d ⟨g, hg⟩) h₂
  have htop : (⊤ : Subgroup Δ) ≤ c.kerSubgroup := hgen ▸ sup_le hle₁ hle₂
  ext g
  exact (OneCocycle.mem_kerSubgroup_iff c g).mp (htop (Subgroup.mem_top g))

theorem invariantsH0_add_le_inf (H₁ H₂ : Subgroup Δ) :
    InvariantsH0 k H₁ M + InvariantsH0 k H₂ M ≤ InvariantsH0 k ↥(H₁ ⊓ H₂) M := by
  refine sup_le ?_ ?_
  · intro m hm
    rw [mem_invariantsH0_iff] at hm ⊢
    exact fun g => hm ⟨g.1, g.2.1⟩
  · intro m hm
    rw [mem_invariantsH0_iff] at hm ⊢
    exact fun g => hm ⟨g.1, g.2.2⟩

/-- Restriction pair `H¹(Δ, M) →ₗ[k] H¹(H₁, M) × H¹(H₂, M)` to two subgroups `H₁, H₂ ≤ Δ`. -/
def resPairSubgroup (H₁ H₂ : Subgroup Δ) :
    CohomologyH1 k Δ M →ₗ[k] CohomologyH1 k H₁ M × CohomologyH1 k H₂ M :=
  LinearMap.prod (resH1 H₁.subtype) (resH1 H₂.subtype)

@[simp]
theorem resPairSubgroup_apply (H₁ H₂ : Subgroup Δ) (z : CohomologyH1 k Δ M) :
    resPairSubgroup H₁ H₂ z = (resH1 H₁.subtype z, resH1 H₂.subtype z) :=
  rfl

/-- **Subgroup-Generation Restriction-Pair Kernel Theorem** (requiring no amalgam freeness):
if `H₁ ⊔ H₂ = ⊤` and `M^{H₁ ⊓ H₂} ≤ M^{H₁} + M^{H₂}`, then
`resPairSubgroup H₁ H₂ : H¹(Δ, M) →ₗ[k] H¹(H₁, M) × H¹(H₂, M)` is injective. -/
theorem resPairSubgroup_injective_of_invariants_le {H₁ H₂ : Subgroup Δ}
    (hgen : H₁ ⊔ H₂ = ⊤)
    (hinv : InvariantsH0 k ↥(H₁ ⊓ H₂) M ≤ InvariantsH0 k H₁ M + InvariantsH0 k H₂ M) :
    Function.Injective (resPairSubgroup (k := k) (M := M) H₁ H₂) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  rw [LinearMap.mem_ker, resPairSubgroup_apply, Prod.mk_eq_zero] at hz
  have hz₁ := hz.1
  have hz₂ := hz.2
  rw [resH1_mkH1, mkH1_eq_zero_iff, mem_oneCoboundary_iff] at hz₁ hz₂
  obtain ⟨x₁, hx₁⟩ := hz₁
  obtain ⟨x₂, hx₂⟩ := hz₂
  have hdiff_inv : x₁ - x₂ ∈ InvariantsH0 k ↥(H₁ ⊓ H₂) M := by
    rw [mem_invariantsH0_iff]
    intro g
    have h₁ := congrArg (fun d => d ⟨g.1, g.2.1⟩) hx₁
    have h₂ := congrArg (fun d => d ⟨g.1, g.2.2⟩) hx₂
    simp only [coboundaryOf_apply, resCocycle_apply, Subgroup.coe_subtype] at h₁ h₂
    have heq : g.1 • x₁ - x₁ = g.1 • x₂ - x₂ := h₁.trans h₂.symm
    change g.1 • (x₁ - x₂) = x₁ - x₂
    rw [smul_sub]
    exact sub_eq_zero.mp (by
      calc
        g.1 • x₁ - g.1 • x₂ - (x₁ - x₂) = (g.1 • x₁ - x₁) - (g.1 • x₂ - x₂) := by abel
        _ = 0 := sub_eq_zero.mpr heq)
  have hsup : x₁ - x₂ ∈ InvariantsH0 k H₁ M ⊔ InvariantsH0 k H₂ M := hinv hdiff_inv
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := Submodule.mem_sup.mp hsup
  rw [mem_invariantsH0_iff] at hm₁ hm₂
  let y : M := x₁ - m₁
  have hy₂ : y = x₂ + m₂ := by
    calc
      x₁ - m₁ = (x₁ - x₂) + x₂ - m₁ := by abel
      _ = (m₁ + m₂) + x₂ - m₁ := by rw [hm_eq]
      _ = x₂ + m₂ := by abel
  have hzero : c - coboundaryOf k Δ M y = 0 := by
    refine cocycle_eq_zero_of_res_sup_eq_top hgen (c - coboundaryOf k Δ M y) ?_ ?_
    · ext g
      rw [map_sub, ← hx₁, resCocycle_coboundaryOf, OneCocycle.sub_apply, coboundaryOf_apply,
        coboundaryOf_apply, OneCocycle.zero_apply]
      change (g • x₁ - x₁) - (g • (x₁ - m₁) - (x₁ - m₁)) = 0
      rw [smul_sub, hm₁ g]
      abel
    · ext g
      rw [map_sub, ← hx₂, resCocycle_coboundaryOf, OneCocycle.sub_apply, coboundaryOf_apply,
        coboundaryOf_apply, OneCocycle.zero_apply, hy₂, smul_add, hm₂ g]
      abel
  rw [mkH1_eq_zero_iff, mem_oneCoboundary_iff]
  exact ⟨y, (eq_of_sub_eq_zero hzero).symm⟩

theorem resPairSubgroup_injective_of_trivial_action {H₁ H₂ : Subgroup Δ}
    (hgen : H₁ ⊔ H₂ = ⊤) (htriv : ∀ (g : Δ) (m : M), g • m = m) :
    Function.Injective (resPairSubgroup (k := k) (M := M) H₁ H₂) := by
  refine resPairSubgroup_injective_of_invariants_le hgen ?_
  intro x _
  have hx₁ : x ∈ InvariantsH0 k H₁ M := by
    rw [mem_invariantsH0_iff]
    exact fun g => htriv g.1 x
  exact Submodule.mem_sup_left hx₁

/-- **Abstract Ihara Degeneracy-Sum Map**:
`(x₁, x₂) ↦ res_{H₁ ⊓ H₂}(x₁) + res_{H₁ ⊓ H₂}(x₂)` on `H¹(H₁, M) × H¹(H₂, M)`. -/
def degeneracySumMap (H₁ H₂ : Subgroup Δ) :
    CohomologyH1 k H₁ M × CohomologyH1 k H₂ M →ₗ[k] CohomologyH1 k ↥(H₁ ⊓ H₂) M :=
  (resH1 (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁))).coprod
    (resH1 (Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂)))

@[simp]
theorem degeneracySumMap_apply (H₁ H₂ : Subgroup Δ)
    (p : CohomologyH1 k H₁ M × CohomologyH1 k H₂ M) :
    degeneracySumMap H₁ H₂ p =
      resH1 (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁)) p.1 +
        resH1 (Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂)) p.2 :=
  rfl

/-- Signed restriction map `z ↦ (res_{H₁}(z), -res_{H₂}(z))` from `H¹(Δ, M)` into
`H¹(H₁, M) × H¹(H₂, M)`. -/
def iharaSignedRes (H₁ H₂ : Subgroup Δ) :
    CohomologyH1 k Δ M →ₗ[k] CohomologyH1 k H₁ M × CohomologyH1 k H₂ M :=
  LinearMap.prod (resH1 H₁.subtype) (-resH1 H₂.subtype)

@[simp]
theorem iharaSignedRes_apply (H₁ H₂ : Subgroup Δ) (z : CohomologyH1 k Δ M) :
    iharaSignedRes H₁ H₂ z = (resH1 H₁.subtype z, -resH1 H₂.subtype z) :=
  rfl

theorem degeneracySumMap_iharaSignedRes (H₁ H₂ : Subgroup Δ) (z : CohomologyH1 k Δ M) :
    degeneracySumMap H₁ H₂ (iharaSignedRes H₁ H₂ z) = 0 := by
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  simp only [iharaSignedRes_apply, degeneracySumMap_apply, map_neg, resH1_mkH1]
  have hEq :
      resCocycle (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁)) (resCocycle H₁.subtype c) =
        resCocycle (Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂)) (resCocycle H₂.subtype c) :=
    rfl
  rw [hEq, add_neg_cancel]

end SubgroupAndIhara

section SubgroupAmalgam

/-- The canonical amalgam diagram `H₁ ⊓ H₂ ↪ H₁` and `H₁ ⊓ H₂ ↪ H₂` indexed by `Bool`. -/
def subgroupAmalgamDiagram {Δ : Type*} [Group Δ] (H₁ H₂ : Subgroup Δ) :
    ∀ b : Bool, ↥(H₁ ⊓ H₂) →* TwoFactorFamily ↥H₁ ↥H₂ b
  | false => Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁)
  | true => Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂)

/-- Lift component homomorphisms from `H₁` and `H₂` into the ambient group `Δ`. -/
def subgroupAmalgamLiftFun {Δ : Type*} [Group Δ] (H₁ H₂ : Subgroup Δ) :
    ∀ b : Bool, TwoFactorFamily ↥H₁ ↥H₂ b →* Δ
  | false => H₁.subtype
  | true => H₂.subtype

theorem subgroupAmalgamLiftCompat {Δ : Type*} [Group Δ] (H₁ H₂ : Subgroup Δ)
    (b : Bool) :
    (subgroupAmalgamLiftFun H₁ H₂ b).comp (subgroupAmalgamDiagram H₁ H₂ b) =
      (H₁ ⊓ H₂).subtype := by
  cases b
  · rfl
  · rfl

/-- The canonical group homomorphism `Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂) →* Δ`
induced by the subgroup inclusions `H₁ ≤ Δ` and `H₂ ≤ Δ`. -/
def subgroupAmalgamToAmbient {Δ : Type*} [Group Δ] (H₁ H₂ : Subgroup Δ) :
    Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂) →* Δ :=
  Monoid.PushoutI.lift
    (subgroupAmalgamLiftFun H₁ H₂)
    (H₁ ⊓ H₂).subtype
    (subgroupAmalgamLiftCompat H₁ H₂)

theorem subgroupAmalgamToAmbient_of_false {Δ : Type*} [Group Δ] (H₁ H₂ : Subgroup Δ) (g : H₁) :
    subgroupAmalgamToAmbient H₁ H₂ (Monoid.PushoutI.of false g) = g.1 :=
  Monoid.PushoutI.lift_of (φ := subgroupAmalgamDiagram H₁ H₂)
    (subgroupAmalgamLiftFun H₁ H₂) (H₁ ⊓ H₂).subtype (subgroupAmalgamLiftCompat H₁ H₂)
    (i := false) g

theorem subgroupAmalgamToAmbient_of_true {Δ : Type*} [Group Δ] (H₁ H₂ : Subgroup Δ) (g : H₂) :
    subgroupAmalgamToAmbient H₁ H₂ (Monoid.PushoutI.of true g) = g.1 :=
  Monoid.PushoutI.lift_of (φ := subgroupAmalgamDiagram H₁ H₂)
    (subgroupAmalgamLiftFun H₁ H₂) (H₁ ⊓ H₂).subtype (subgroupAmalgamLiftCompat H₁ H₂)
    (i := true) g

theorem sup_eq_top_of_subgroupAmalgam_surjective {Δ : Type*} [Group Δ] {H₁ H₂ : Subgroup Δ}
    (hsurj : Function.Surjective (subgroupAmalgamToAmbient H₁ H₂)) :
    H₁ ⊔ H₂ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨γ, rfl⟩ := hsurj x
  refine Monoid.PushoutI.induction_on
    (motive := fun γ => subgroupAmalgamToAmbient H₁ H₂ γ ∈ H₁ ⊔ H₂) γ ?_ ?_ ?_
  · intro b g
    cases b
    · exact (subgroupAmalgamToAmbient_of_false H₁ H₂ g).symm ▸
        Subgroup.mem_sup_left (g : ↥H₁).2
    · exact (subgroupAmalgamToAmbient_of_true H₁ H₂ g).symm ▸
        Subgroup.mem_sup_right (g : ↥H₂).2
  · intro h
    rw [subgroupAmalgamToAmbient, Monoid.PushoutI.lift_base]
    exact Subgroup.mem_sup_left h.2.1
  · intro u v ihu ihv
    rw [map_mul]
    exact mul_mem ihu ihv

end SubgroupAmalgam

section IharaTheorems

variable {k Δ M : Type*} [CommRing k] [Group Δ] [AddCommGroup M]
  [Module k M] [DistribMulAction Δ M] [SMulCommClass Δ k M]

theorem exact_iharaSignedRes_degeneracySumMap {H₁ H₂ : Subgroup Δ}
    (hamalg : Function.Bijective (subgroupAmalgamToAmbient H₁ H₂)) :
    Function.Exact
      (iharaSignedRes (k := k) (M := M) H₁ H₂)
      (degeneracySumMap (k := k) (M := M) H₁ H₂) := by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · ext z
    exact degeneracySumMap_iharaSignedRes H₁ H₂ z
  · rintro ⟨z₁, z₂⟩ hsum
    let e : Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂) ≃* Δ :=
      MulEquiv.ofBijective (subgroupAmalgamToAmbient H₁ H₂) hamalg
    let _ : DistribMulAction (Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂)) M :=
      DistribMulAction.compHom M e.toMonoidHom
    have _ : SMulCommClass (Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂)) k M :=
      ⟨fun γ r m => smul_comm (e γ) r m⟩
    let _ : ∀ b : Bool, DistribMulAction (TwoFactorFamily ↥H₁ ↥H₂ b) M := fun b =>
      Bool.casesOn b
        (inferInstance : DistribMulAction ↥H₁ M)
        (inferInstance : DistribMulAction ↥H₂ M)
    have _ : ∀ b : Bool, SMulCommClass (TwoFactorFamily ↥H₁ ↥H₂ b) k M := fun b =>
      Bool.casesOn b
        (inferInstance : SMulCommClass ↥H₁ k M)
        (inferInstance : SMulCommClass ↥H₂ k M)
    have _ :
        ∀ b : Bool, CompatibleAction M (Monoid.PushoutI.of (φ := subgroupAmalgamDiagram H₁ H₂) b) :=
      fun b => by
        cases b
        · refine ⟨fun g m => ?_⟩
          let g' : ↥H₁ := g
          change subgroupAmalgamToAmbient H₁ H₂ (Monoid.PushoutI.of false g') • m = g' • m
          rw [subgroupAmalgamToAmbient_of_false]
          rfl
        · refine ⟨fun g m => ?_⟩
          let g' : ↥H₂ := g
          change subgroupAmalgamToAmbient H₁ H₂ (Monoid.PushoutI.of true g') • m = g' • m
          rw [subgroupAmalgamToAmbient_of_true]
          rfl
    have _ : ∀ b : Bool, CompatibleAction M (subgroupAmalgamDiagram H₁ H₂ b) := fun b =>
      Bool.casesOn b
        (compatibleAction_inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁))
        (compatibleAction_inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂))
    have _ : CompatibleAction M e.toMonoidHom := ⟨fun _ _ => rfl⟩
    let z₁' : CohomologyH1 k (TwoFactorFamily ↥H₁ ↥H₂ false) M := z₁
    let z₂' : CohomologyH1 k (TwoFactorFamily ↥H₁ ↥H₂ true) M := z₂
    have hdiff :
        mvResDiffH1 (k := k) (M := M) (subgroupAmalgamDiagram H₁ H₂) (z₁', -z₂') = 0 := by
      rw [mvResDiffH1_apply, map_neg, sub_neg_eq_add]
      exact hsum
    obtain ⟨w, hw⟩ :=
      (exact_mvResPairH1_mvResDiffH1 (k := k) (M := M) (subgroupAmalgamDiagram H₁ H₂)
        (z₁', -z₂')).mp hdiff
    let z : CohomologyH1 k Δ M := (resH1LinearEquivOfMulEquiv (k := k) (M := M) e).symm w
    have hres_w : resH1 e.toMonoidHom z = w :=
      (resH1LinearEquivOfMulEquiv (k := k) (M := M) e).apply_symm_apply w
    refine ⟨z, ?_⟩
    obtain ⟨c, hc⟩ := mkH1_surjective z
    rw [← hc] at hres_w ⊢
    have hw_eq :
        mvResPairH1 (subgroupAmalgamDiagram H₁ H₂) (mkH1 (resCocycle e.toMonoidHom c)) =
          (z₁', -z₂') := by
      rw [← resH1_mkH1, hres_w, hw]
    have hw₁ : resH1 H₁.subtype (mkH1 c) = z₁ := by
      have hfst :
          mkH1 (resCocycle (Monoid.PushoutI.of (φ := subgroupAmalgamDiagram H₁ H₂) false)
            (resCocycle e.toMonoidHom c)) = z₁' := by
        have hf0 := congrArg Prod.fst hw_eq
        rwa [mvResPairH1_apply, resH1_mkH1] at hf0
      have hc_eq :
          resCocycle H₁.subtype c =
            (resCocycle (Monoid.PushoutI.of (φ := subgroupAmalgamDiagram H₁ H₂) false)
              (resCocycle e.toMonoidHom c) : OneCocycle k ↥H₁ M) :=
        OneCocycle.ext fun g => congrArg c (subgroupAmalgamToAmbient_of_false H₁ H₂ g).symm
      exact (resH1_mkH1 H₁.subtype c).trans ((congrArg mkH1 hc_eq).trans hfst)
    have hw₂ : resH1 H₂.subtype (mkH1 c) = -z₂ := by
      have hsnd :
          mkH1 (resCocycle (Monoid.PushoutI.of (φ := subgroupAmalgamDiagram H₁ H₂) true)
            (resCocycle e.toMonoidHom c)) = -z₂' := by
        have hs0 := congrArg Prod.snd hw_eq
        rwa [mvResPairH1_apply, resH1_mkH1] at hs0
      have hc_eq :
          resCocycle H₂.subtype c =
            (resCocycle (Monoid.PushoutI.of (φ := subgroupAmalgamDiagram H₁ H₂) true)
              (resCocycle e.toMonoidHom c) : OneCocycle k ↥H₂ M) :=
        OneCocycle.ext fun g => congrArg c (subgroupAmalgamToAmbient_of_true H₁ H₂ g).symm
      exact (resH1_mkH1 H₂.subtype c).trans ((congrArg mkH1 hc_eq).trans hsnd)
    rw [iharaSignedRes_apply, hw₁, hw₂, neg_neg]

/-- **Abstract Ihara Degeneracy-Sum Kernel Equivalence**: when `Δ` is the amalgamated free product
of `H₁` and `H₂` over `H₁ ⊓ H₂` and `M^{H₁ ⊓ H₂} = M^{H₁} + M^{H₂}`, the kernel of
`degeneracySumMap H₁ H₂` is canonically `k`-linearly isomorphic to `CohomologyH1 k Δ M` via
`z ↦ (res_{H₁}(z), -res_{H₂}(z))`. -/
noncomputable def iharaAbstractDegeneracyKernelEquiv {H₁ H₂ : Subgroup Δ}
    (hamalg : Function.Bijective (subgroupAmalgamToAmbient H₁ H₂))
    (hinv : InvariantsH0 k ↥(H₁ ⊓ H₂) M = InvariantsH0 k H₁ M + InvariantsH0 k H₂ M) :
    LinearMap.ker (degeneracySumMap (k := k) (M := M) H₁ H₂) ≃ₗ[k] CohomologyH1 k Δ M := by
  let toKer : CohomologyH1 k Δ M →ₗ[k]
      LinearMap.ker (degeneracySumMap (k := k) (M := M) H₁ H₂) :=
    (iharaSignedRes H₁ H₂).codRestrict
      (LinearMap.ker (degeneracySumMap H₁ H₂))
      (degeneracySumMap_iharaSignedRes H₁ H₂)
  have hinj_pair : Function.Injective (resPairSubgroup (k := k) (M := M) H₁ H₂) :=
    resPairSubgroup_injective_of_invariants_le
      (sup_eq_top_of_subgroupAmalgam_surjective hamalg.2) hinv.le
  have hinj : Function.Injective toKer := by
    intro z₁ z₂ hz
    apply hinj_pair
    have hp : iharaSignedRes H₁ H₂ z₁ = iharaSignedRes H₁ H₂ z₂ := congrArg Subtype.val hz
    have hp₁ : resH1 H₁.subtype z₁ = resH1 H₁.subtype z₂ :=
      congrArg (fun p : _ × _ => p.1) hp
    have hp₂ : -resH1 H₂.subtype z₁ = -resH1 H₂.subtype z₂ :=
      congrArg (fun p : _ × _ => p.2) hp
    exact Prod.ext hp₁ (neg_injective hp₂)
  have hsurj : Function.Surjective toKer := by
    rintro ⟨p, hp⟩
    obtain ⟨z, hz⟩ := (exact_iharaSignedRes_degeneracySumMap hamalg p).mp hp
    exact ⟨z, Subtype.ext hz⟩
  exact (LinearEquiv.ofBijective toKer ⟨hinj, hsurj⟩).symm

/-- **Abstract Ihara Degeneracy-Sum Kernel Theorem**: identifies `ker (degeneracySumMap H₁ H₂)`
with `range (iharaSignedRes H₁ H₂)` and records its `k`-linear isomorphism with `H¹(Δ, M)`. -/
theorem ihara_abstract_degeneracy_kernel_eq {H₁ H₂ : Subgroup Δ}
    (hamalg : Function.Bijective (subgroupAmalgamToAmbient H₁ H₂))
    (hinv : InvariantsH0 k ↥(H₁ ⊓ H₂) M = InvariantsH0 k H₁ M + InvariantsH0 k H₂ M) :
    LinearMap.ker (degeneracySumMap (k := k) (M := M) H₁ H₂) =
        LinearMap.range (iharaSignedRes (k := k) (M := M) H₁ H₂) ∧
      Nonempty
        (LinearMap.ker (degeneracySumMap (k := k) (M := M) H₁ H₂) ≃ₗ[k] CohomologyH1 k Δ M) :=
  ⟨Submodule.ext fun p => exact_iharaSignedRes_degeneracySumMap hamalg p,
    ⟨iharaAbstractDegeneracyKernelEquiv hamalg hinv⟩⟩

/-- **Abstract Ihara Injectivity Criterion**: under the amalgam and invariant-sum hypotheses,
`degeneracySumMap H₁ H₂` is injective iff `CohomologyH1 k Δ M` is subsingleton (`= 0`). -/
theorem ihara_abstract_injective_of_h1_trivial {H₁ H₂ : Subgroup Δ}
    (hamalg : Function.Bijective (subgroupAmalgamToAmbient H₁ H₂))
    (hinv : InvariantsH0 k ↥(H₁ ⊓ H₂) M = InvariantsH0 k H₁ M + InvariantsH0 k H₂ M) :
    Function.Injective (degeneracySumMap (k := k) (M := M) H₁ H₂) ↔
      Subsingleton (CohomologyH1 k Δ M) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (iharaAbstractDegeneracyKernelEquiv hamalg hinv).subsingleton_congr

/-- **Hecke-Algebra Localization Injectivity Theorem**: for any commutative ring `T` of operators
acting compatibly on `H¹(Δ, M)`, `H¹(H₁, M)`, `H¹(H₂, M)`, and `H¹(H₁ ⊓ H₂, M)`, if `t ∈ S` (for a
multiplicative submonoid `S : Submonoid T`) annihilates `H¹(Δ, M)`, then the `S`-localized
degeneracy-sum map is injective on any localized modules `(L₁, f₁)` and `(L₂, f₂)`. -/
theorem ihara_localized_degeneracy_injective
    {H₁ H₂ : Subgroup Δ}
    (hamalg : Function.Bijective (subgroupAmalgamToAmbient H₁ H₂))
    {T : Type*} [CommRing T] (S : Submonoid T)
    [Module T (CohomologyH1 k Δ M)] [Module T (CohomologyH1 k H₁ M)]
    [Module T (CohomologyH1 k H₂ M)] [Module T (CohomologyH1 k ↥(H₁ ⊓ H₂) M)]
    (hT_res₁ : ∀ (t : T) (z : CohomologyH1 k Δ M),
      resH1 H₁.subtype (t • z) = t • resH1 H₁.subtype z)
    (hT_res₂ : ∀ (t : T) (z : CohomologyH1 k Δ M),
      resH1 H₂.subtype (t • z) = t • resH1 H₂.subtype z)
    (hT_inc₁ : ∀ (t : T) (x₁ : CohomologyH1 k H₁ M),
      resH1 (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁)) (t • x₁) =
        t • resH1 (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁)) x₁)
    (hT_inc₂ : ∀ (t : T) (x₂ : CohomologyH1 k H₂ M),
      resH1 (Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂)) (t • x₂) =
        t • resH1 (Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂)) x₂)
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module T L₁] [AddCommGroup L₂] [Module T L₂]
    (f₁ : CohomologyH1 k H₁ M × CohomologyH1 k H₂ M →ₗ[T] L₁) [IsLocalizedModule S f₁]
    (f₂ : CohomologyH1 k ↥(H₁ ⊓ H₂) M →ₗ[T] L₂) [IsLocalizedModule S f₂]
    {t : T} (htS : t ∈ S) (hann : ∀ z : CohomologyH1 k Δ M, t • z = 0) :
    let sumT : CohomologyH1 k H₁ M × CohomologyH1 k H₂ M →ₗ[T] CohomologyH1 k ↥(H₁ ⊓ H₂) M :=
      { toFun := degeneracySumMap H₁ H₂
        map_add' := (degeneracySumMap H₁ H₂).map_add
        map_smul' := fun r p => by
          simp only [degeneracySumMap_apply, Prod.smul_fst, Prod.smul_snd, hT_inc₁, hT_inc₂,
            RingHom.id_apply, smul_add] }
    Function.Injective (IsLocalizedModule.map S f₁ f₂ sumT) := by
  intro sumT
  let resT : CohomologyH1 k Δ M →ₗ[T] CohomologyH1 k H₁ M × CohomologyH1 k H₂ M :=
    { toFun := iharaSignedRes H₁ H₂
      map_add' := (iharaSignedRes H₁ H₂).map_add
      map_smul' := fun r z => by
        simp only [iharaSignedRes_apply, hT_res₁, hT_res₂, RingHom.id_apply, smul_neg,
          Prod.smul_mk] }
  have hexactT : Function.Exact resT sumT := exact_iharaSignedRes_degeneracySumMap hamalg
  have hexactLoc :=
    IsLocalizedModule.map_exact S
      (LocalizedModule.mkLinearMap S (CohomologyH1 k Δ M)) f₁ f₂ resT sumT hexactT
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  obtain ⟨x, rfl⟩ := (hexactLoc y).mp hy
  have hx_zero : x = 0 := by
    refine LocalizedModule.induction_on (fun z s => ?_) x
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    refine ⟨⟨t, htS⟩, ?_⟩
    simp only [one_smul, smul_zero]
    exact hann z
  rw [hx_zero, map_zero]

end IharaTheorems

/-! ### 3. Concrete Amalgam Witnesses (`ℤ * ℤ`, `SL₂(ℤ)`, `PSL₂(ℤ)`) and Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Factor inclusions `G false →* G false × G true` and `G true →* G false × G true`. -/
def freeProductAbFun {G : Bool → Type*} [∀ b, Group (G b)] :
    ∀ b : Bool, G b →* G false × G true
  | false => MonoidHom.inl (G false) (G true)
  | true => MonoidHom.inr (G false) (G true)

/-- Factor homomorphisms into the subgroup amalgam of `Monoid.PushoutI φ`. -/
def freeProductInvFun {G : Bool → Type*} [∀ b, Group (G b)]
    (φ : ∀ b : Bool, Unit →* G b) :
    ∀ b : Bool, G b →*
      Monoid.PushoutI
        (subgroupAmalgamDiagram
          (Monoid.PushoutI.of (φ := φ) false).range
          (Monoid.PushoutI.of (φ := φ) true).range)
  | false => (Monoid.PushoutI.of false).comp (Monoid.PushoutI.of (φ := φ) false).rangeRestrict
  | true => (Monoid.PushoutI.of true).comp (Monoid.PushoutI.of (φ := φ) true).rangeRestrict

/-- General free-product subgroup-amalgam bijection: for any pair of groups `G : Bool → Type*`
amalgamated over `Unit`, `Monoid.PushoutI φ` is canonically isomorphic via
`subgroupAmalgamToAmbient` to the amalgam of its two factor subgroups over their trivial
intersection. -/
theorem freeProduct_inf_eq_bot_and_bijective {G : Bool → Type*} [∀ b, Group (G b)]
    (φ : ∀ b : Bool, Unit →* G b) :
    (Monoid.PushoutI.of (φ := φ) false).range ⊓ (Monoid.PushoutI.of (φ := φ) true).range = ⊥ ∧
      Function.Bijective
        (subgroupAmalgamToAmbient
          (Monoid.PushoutI.of (φ := φ) false).range
          (Monoid.PushoutI.of (φ := φ) true).range) := by
  let H₁ := (Monoid.PushoutI.of (φ := φ) false).range
  let H₂ := (Monoid.PushoutI.of (φ := φ) true).range
  have abCompat : ∀ b : Bool,
      (freeProductAbFun b).comp (φ b) = (1 : Unit →* G false × G true) := by
    intro b
    refine MonoidHom.ext (fun u => ?_)
    cases u
    change freeProductAbFun b (φ b 1) = 1
    rw [map_one, map_one]
  let ab : Monoid.PushoutI φ →* G false × G true :=
    Monoid.PushoutI.lift freeProductAbFun (1 : Unit →* G false × G true) abCompat
  have hinf : H₁ ⊓ H₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro γ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have hab := congrArg ab hy
    rw [Monoid.PushoutI.lift_of (φ := φ) freeProductAbFun _ abCompat x,
      Monoid.PushoutI.lift_of (φ := φ) freeProductAbFun _ abCompat y] at hab
    change ((1 : G false), y) = (x, (1 : G true)) at hab
    rw [Prod.mk.injEq] at hab
    rw [← hab.1, map_one]
    exact Subgroup.one_mem ⊥
  have invCompat : ∀ b : Bool,
      (freeProductInvFun φ b).comp (φ b) =
        (1 : Unit →* Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂)) := by
    intro b
    refine MonoidHom.ext (fun u => ?_)
    cases u
    change freeProductInvFun φ b (φ b 1) = 1
    rw [map_one, map_one]
  let invMap : Monoid.PushoutI φ →* Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂) :=
    Monoid.PushoutI.lift (freeProductInvFun φ)
      (1 : Unit →* Monoid.PushoutI (subgroupAmalgamDiagram H₁ H₂)) invCompat
  have hleft : Function.LeftInverse invMap (subgroupAmalgamToAmbient H₁ H₂) := by
    have hcomp : invMap.comp (subgroupAmalgamToAmbient H₁ H₂) = MonoidHom.id _ := by
      refine Monoid.PushoutI.hom_ext_nonempty (fun b => ?_)
      cases b
      · ext ⟨γ, hγ⟩
        obtain ⟨x, rfl⟩ := hγ
        exact Monoid.PushoutI.lift_of (φ := φ) (freeProductInvFun φ) _ invCompat x
      · ext ⟨γ, hγ⟩
        obtain ⟨y, rfl⟩ := hγ
        exact Monoid.PushoutI.lift_of (φ := φ) (freeProductInvFun φ) _ invCompat y
    exact fun w => DFunLike.congr_fun hcomp w
  have hright : Function.RightInverse invMap (subgroupAmalgamToAmbient H₁ H₂) := by
    have hcomp : (subgroupAmalgamToAmbient H₁ H₂).comp invMap = MonoidHom.id _ := by
      refine Monoid.PushoutI.hom_ext_nonempty (fun b => ?_)
      ext x
      cases b
      · change subgroupAmalgamToAmbient H₁ H₂ (invMap (Monoid.PushoutI.of false x)) =
          Monoid.PushoutI.of false x
        rw [Monoid.PushoutI.lift_of (φ := φ) (freeProductInvFun φ) _ invCompat x]
        exact subgroupAmalgamToAmbient_of_false H₁ H₂ _
      · change subgroupAmalgamToAmbient H₁ H₂ (invMap (Monoid.PushoutI.of true x)) =
          Monoid.PushoutI.of true x
        rw [Monoid.PushoutI.lift_of (φ := φ) (freeProductInvFun φ) _ invCompat x]
        exact subgroupAmalgamToAmbient_of_true H₁ H₂ _
    exact fun γ => DFunLike.congr_fun hcomp γ
  exact ⟨hinf, ⟨hleft.injective, hright.surjective⟩⟩

/-- Left factor subgroup of `FreeGroupTwo = ℤ * ℤ`. -/
def freeGroupTwoLeftSubgroup : Subgroup FreeGroupTwo :=
  (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) false).range

/-- Right factor subgroup of `FreeGroupTwo = ℤ * ℤ`. -/
def freeGroupTwoRightSubgroup : Subgroup FreeGroupTwo :=
  (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) true).range

theorem freeGroupTwo_inf_eq_bot :
    freeGroupTwoLeftSubgroup ⊓ freeGroupTwoRightSubgroup = ⊥ :=
  (freeProduct_inf_eq_bot_and_bijective freeGroupTwoDiagram).1

theorem freeGroupTwo_bijective_subgroupAmalgamToAmbient :
    Function.Bijective
      (subgroupAmalgamToAmbient freeGroupTwoLeftSubgroup freeGroupTwoRightSubgroup) :=
  (freeProduct_inf_eq_bot_and_bijective freeGroupTwoDiagram).2

/-- Concrete unconditional witness inhabiting `ihara_abstract_degeneracy_kernel_eq` with nontrivial
cohomology on `FreeGroupTwo = ℤ * ℤ`. -/
theorem freeGroupTwo_degeneracy_ker_nontrivial :
    Nontrivial
      (LinearMap.ker
        (degeneracySumMap (k := ℤ) (M := TrivialActionModule ℤ)
          freeGroupTwoLeftSubgroup freeGroupTwoRightSubgroup)) := by
  have hinv :
      InvariantsH0 ℤ ↥(freeGroupTwoLeftSubgroup ⊓ freeGroupTwoRightSubgroup)
          (TrivialActionModule ℤ) =
        InvariantsH0 ℤ freeGroupTwoLeftSubgroup (TrivialActionModule ℤ) +
          InvariantsH0 ℤ freeGroupTwoRightSubgroup (TrivialActionModule ℤ) := by
    refine le_antisymm ?_ (invariantsH0_add_le_inf _ _)
    intro x _
    have hx₁ : x ∈ InvariantsH0 ℤ freeGroupTwoLeftSubgroup (TrivialActionModule ℤ) := by
      rw [mem_invariantsH0_iff]
      exact fun _ => rfl
    exact Submodule.mem_sup_left hx₁
  let e := iharaAbstractDegeneracyKernelEquiv
    freeGroupTwo_bijective_subgroupAmalgamToAmbient hinv
  refine ⟨e.symm (mkH1 freeGroupTwoFstCocycle), 0, fun h => ?_⟩
  apply mkH1_freeGroupTwoFstCocycle_ne_zero
  have he := congrArg e h
  rw [LinearEquiv.apply_symm_apply, map_zero] at he
  exact he

/-- Free product diagram `1 → ℤ/2ℤ` and `1 → ℤ/3ℤ` realizing `PSL₂(ℤ) ≅ ℤ/2ℤ * ℤ/3ℤ`. -/
def projectiveModularDiagram :
    ∀ b : Bool, Unit →* TwoFactorFamily (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) b
  | false => 1
  | true => 1

/-- The projective modular group `PSL₂(ℤ) ≅ ℤ/2ℤ * ℤ/3ℤ`. -/
abbrev ProjectiveModularAmalgam : Type :=
  Monoid.PushoutI projectiveModularDiagram

/-- Left (`ℤ/2ℤ`) elliptic subgroup of `ProjectiveModularAmalgam`. -/
def projectiveModularLeftSubgroup : Subgroup ProjectiveModularAmalgam :=
  (Monoid.PushoutI.of (φ := projectiveModularDiagram) false).range

/-- Right (`ℤ/3ℤ`) elliptic subgroup of `ProjectiveModularAmalgam`. -/
def projectiveModularRightSubgroup : Subgroup ProjectiveModularAmalgam :=
  (Monoid.PushoutI.of (φ := projectiveModularDiagram) true).range

theorem projectiveModular_bijective_subgroupAmalgamToAmbient :
    Function.Bijective
      (subgroupAmalgamToAmbient projectiveModularLeftSubgroup projectiveModularRightSubgroup) :=
  (freeProduct_inf_eq_bot_and_bijective projectiveModularDiagram).2

/-- Unconditional vanishing `H¹(PSL₂(ℤ), 𝔽₅) = 0` and injectivity of `degeneracySumMap` over a
prime `p = 5` coprime to the elliptic torsion orders `2` and `3`. -/
theorem projectiveModular_degeneracySumMap_injective_mod5 :
    Subsingleton (CohomologyH1 (ZMod 5) ProjectiveModularAmalgam (TrivialActionModule (ZMod 5))) ∧
      Function.Injective
        (degeneracySumMap (k := ZMod 5) (M := TrivialActionModule (ZMod 5))
          projectiveModularLeftSubgroup projectiveModularRightSubgroup) := by
  have hbij := projectiveModular_bijective_subgroupAmalgamToAmbient
  have hinv :
      InvariantsH0 (ZMod 5)
          ↥(projectiveModularLeftSubgroup ⊓ projectiveModularRightSubgroup)
          (TrivialActionModule (ZMod 5)) =
        InvariantsH0 (ZMod 5) projectiveModularLeftSubgroup (TrivialActionModule (ZMod 5)) +
          InvariantsH0 (ZMod 5) projectiveModularRightSubgroup (TrivialActionModule (ZMod 5)) := by
    refine le_antisymm ?_ (invariantsH0_add_le_inf _ _)
    intro x _
    have hx₁ : x ∈ InvariantsH0 (ZMod 5) projectiveModularLeftSubgroup
        (TrivialActionModule (ZMod 5)) := by
      rw [mem_invariantsH0_iff]
      exact fun _ => rfl
    exact Submodule.mem_sup_left hx₁
  have hsub :
      Subsingleton
        (CohomologyH1 (ZMod 5) ProjectiveModularAmalgam (TrivialActionModule (ZMod 5))) := by
    refine ⟨fun z₁ z₂ => ?_⟩
    apply resPairSubgroup_injective_of_trivial_action
      (sup_eq_top_of_subgroupAmalgam_surjective hbij.2) TrivialActionModule.trivial_smul
    obtain ⟨c₁, rfl⟩ := mkH1_surjective z₁
    obtain ⟨c₂, rfl⟩ := mkH1_surjective z₂
    have hc_zero :
        ∀ c : OneCocycle (ZMod 5) ProjectiveModularAmalgam (TrivialActionModule (ZMod 5)),
          resPairSubgroup projectiveModularLeftSubgroup projectiveModularRightSubgroup (mkH1 c) =
            0 := by
      intro c
      ext1
      · change mkH1 (resCocycle projectiveModularLeftSubgroup.subtype c) = 0
        suffices h : resCocycle projectiveModularLeftSubgroup.subtype c = 0 by rw [h, map_zero]
        ext ⟨_, ⟨x, rfl⟩⟩
        have hx2 : x * x = 1 := by
          have ha2 : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
          exact ha2 x
        have hv2 : ∀ v : ZMod 5, v + v = 0 → v = 0 := by decide
        let d₀ := resCocycle (Monoid.PushoutI.of (φ := projectiveModularDiagram) false) c
        have hstep := d₀.map_mul_cocycle x x
        rw [hx2, OneCocycle.map_one, TrivialActionModule.trivial_smul] at hstep
        exact hv2 (d₀ x).val (congrArg TrivialActionModule.val hstep.symm)
      · change mkH1 (resCocycle projectiveModularRightSubgroup.subtype c) = 0
        suffices h : resCocycle projectiveModularRightSubgroup.subtype c = 0 by rw [h, map_zero]
        ext ⟨_, ⟨y, rfl⟩⟩
        have hy3 : y * (y * y) = 1 := by
          have ha3 : ∀ a : Multiplicative (ZMod 3), a * (a * a) = 1 := by decide
          exact ha3 y
        have hv3 : ∀ v : ZMod 5, v + (v + v) = 0 → v = 0 := by decide
        let d₁ := resCocycle (Monoid.PushoutI.of (φ := projectiveModularDiagram) true) c
        have hstep1 := d₁.map_mul_cocycle y (y * y)
        have hstep2 := d₁.map_mul_cocycle y y
        rw [hy3, OneCocycle.map_one, hstep2, TrivialActionModule.trivial_smul,
          TrivialActionModule.trivial_smul] at hstep1
        exact hv3 (d₁ y).val (congrArg TrivialActionModule.val hstep1.symm)
    rw [hc_zero c₁, hc_zero c₂]
  exact ⟨hsub, (ihara_abstract_injective_of_h1_trivial hbij hinv).mpr hsub⟩

/-- Concrete unconditional witness for `ihara_localized_degeneracy_injective`: on `PSL₂(ℤ)` with
`ZMod 30` coefficients (`k = T = ZMod 30`), the operator `t = 6` annihilates
`H¹(PSL₂(ℤ), ℤ/30ℤ)` (while `0 ∉ S = Submonoid.powers (6 : ZMod 30)` since `6² ≡ 6 mod 30`), and
localizing at `S` renders `degeneracySumMap` injective onto a nontrivial `𝔽₅`-module. -/
theorem projectiveModular_localized_degeneracy_injective_mod30 :
    let S : Submonoid (ZMod 30) := Submonoid.powers (6 : ZMod 30)
    let M₃₀ := TrivialActionModule (ZMod 30)
    let H₁ := projectiveModularLeftSubgroup
    let H₂ := projectiveModularRightSubgroup
    Function.Injective
      (IsLocalizedModule.map S
        (LocalizedModule.mkLinearMap S (CohomologyH1 (ZMod 30) H₁ M₃₀ ×
          CohomologyH1 (ZMod 30) H₂ M₃₀))
        (LocalizedModule.mkLinearMap S (CohomologyH1 (ZMod 30) ↥(H₁ ⊓ H₂) M₃₀))
        (degeneracySumMap (k := ZMod 30) (M := M₃₀) H₁ H₂)) := by
  intro S M₃₀ H₁ H₂
  have hbij := projectiveModular_bijective_subgroupAmalgamToAmbient
  have hgen := sup_eq_top_of_subgroupAmalgam_surjective hbij.2
  refine ihara_localized_degeneracy_injective
    hbij S
    (fun t z => (resH1 H₁.subtype).map_smul t z)
    (fun t z => (resH1 H₂.subtype).map_smul t z)
    (fun t x₁ => (resH1 (Subgroup.inclusion (inf_le_left : H₁ ⊓ H₂ ≤ H₁))).map_smul t x₁)
    (fun t x₂ => (resH1 (Subgroup.inclusion (inf_le_right : H₁ ⊓ H₂ ≤ H₂))).map_smul t x₂)
    (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _)
    (Submonoid.mem_powers (6 : ZMod 30)) ?_
  intro z
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  rw [← map_smul]
  suffices hzero : (6 : ZMod 30) • c = 0 by rw [hzero, map_zero]
  refine cocycle_eq_zero_of_res_sup_eq_top hgen ((6 : ZMod 30) • c) ?_ ?_
  · ext ⟨_, ⟨x, rfl⟩⟩
    have hx2 : x * x = 1 := by
      have ha2 : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
      exact ha2 x
    have hv2 : ∀ v : ZMod 30, v + v = 0 → (6 : ZMod 30) * v = 0 := by decide
    let d₀ := resCocycle (Monoid.PushoutI.of (φ := projectiveModularDiagram) false) c
    have hs := d₀.map_mul_cocycle x x
    rw [hx2, OneCocycle.map_one, TrivialActionModule.trivial_smul] at hs
    exact hv2 (d₀ x).val (congrArg TrivialActionModule.val hs.symm)
  · ext ⟨_, ⟨y, rfl⟩⟩
    have hy3 : y * (y * y) = 1 := by
      have ha3 : ∀ a : Multiplicative (ZMod 3), a * (a * a) = 1 := by decide
      exact ha3 y
    have hv3 : ∀ v : ZMod 30, v + (v + v) = 0 → (6 : ZMod 30) * v = 0 := by decide
    let d₁ := resCocycle (Monoid.PushoutI.of (φ := projectiveModularDiagram) true) c
    have hs1 := d₁.map_mul_cocycle y (y * y)
    have hs2 := d₁.map_mul_cocycle y y
    rw [hy3, OneCocycle.map_one, hs2, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul] at hs1
    exact hv3 (d₁ y).val (congrArg TrivialActionModule.val hs1.symm)

/-- Vanishing `H¹(SL₂(ℤ), 𝔽₅) = 0` deduced from `mayer_vietoris_amalgam_exact` on
`ModularAmalgam = ℤ/4ℤ *_{ℤ/2ℤ} ℤ/6ℤ`. -/
theorem modularAmalgam_subsingleton_h1_mod5 :
    Subsingleton (CohomologyH1 (ZMod 5) ModularAmalgam (TrivialActionModule (ZMod 5))) := by
  refine ⟨fun z₁ z₂ => ?_⟩
  suffices hpair_inj :
      Function.Injective
        (mvResPairH1 (k := ZMod 5) (M := TrivialActionModule (ZMod 5)) modularAmalgamDiagram) by
    apply hpair_inj
    have hzero :
        ∀ z : CohomologyH1 (ZMod 5) ModularAmalgam (TrivialActionModule (ZMod 5)),
          mvResPairH1 modularAmalgamDiagram z = 0 := by
      intro z
      obtain ⟨c, rfl⟩ := mkH1_surjective z
      ext1
      · change mkH1 (resCocycle (Monoid.PushoutI.of false) c) = 0
        suffices h : resCocycle (Monoid.PushoutI.of (φ := modularAmalgamDiagram) false) c = 0 by
          rw [h, map_zero]
        ext x
        have hx4 : (x * x) * (x * x) = 1 := by
          have ha4 : ∀ a : Multiplicative (ZMod 4), (a * a) * (a * a) = 1 := by decide
          exact ha4 x
        have hv4 : ∀ v : ZMod 5, (v + v) + (v + v) = 0 → v = 0 := by decide
        let d₀ := resCocycle (Monoid.PushoutI.of (φ := modularAmalgamDiagram) false) c
        have hs1 := d₀.map_mul_cocycle (x * x) (x * x)
        have hs2 := d₀.map_mul_cocycle x x
        rw [hx4, OneCocycle.map_one, hs2, TrivialActionModule.trivial_smul,
          TrivialActionModule.trivial_smul] at hs1
        exact hv4 (d₀ x).val (congrArg TrivialActionModule.val hs1.symm)
      · change mkH1 (resCocycle (Monoid.PushoutI.of true) c) = 0
        suffices h : resCocycle (Monoid.PushoutI.of (φ := modularAmalgamDiagram) true) c = 0 by
          rw [h, map_zero]
        ext y
        have hy6 : ((y * y) * y) * ((y * y) * y) = 1 := by
          have ha6 : ∀ a : Multiplicative (ZMod 6), ((a * a) * a) * ((a * a) * a) = 1 := by decide
          exact ha6 y
        have hv6 : ∀ v : ZMod 5, ((v + v) + v) + ((v + v) + v) = 0 → v = 0 := by decide
        let d₁ := resCocycle (Monoid.PushoutI.of (φ := modularAmalgamDiagram) true) c
        have hs1 := d₁.map_mul_cocycle ((y * y) * y) ((y * y) * y)
        have hs2 := d₁.map_mul_cocycle (y * y) y
        have hs3 := d₁.map_mul_cocycle y y
        rw [hy6, OneCocycle.map_one, hs2, hs3, TrivialActionModule.trivial_smul,
          TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul] at hs1
        exact hv6 (d₁ y).val (congrArg TrivialActionModule.val hs1.symm)
    rw [hzero z₁, hzero z₂]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨m, rfl⟩ :=
    (exact_connectingH0ToH1_mvResPairH1
      (k := ZMod 5) (M := TrivialActionModule (ZMod 5)) modularAmalgamDiagram z).mp hz
  have hm_range :
      m ∈ Set.range
        (mvInvariantsDiff (k := ZMod 5) (M := TrivialActionModule (ZMod 5))
          modularAmalgamDiagram) := by
    refine ⟨(⟨m.1, fun _ => rfl⟩, 0), ?_⟩
    ext
    rw [coe_mvInvariantsDiff_apply, ZeroMemClass.coe_zero, sub_zero]
  exact (exact_mvInvariantsDiff_connectingH0ToH1
    (k := ZMod 5) (M := TrivialActionModule (ZMod 5)) modularAmalgamDiagram m).mpr hm_range

/-- **Sharpness Counterexample (Amalgam Connecting Map)**: on `SignModThreeModule`,
`M^{H₀} ≠ M^{G₀} + M^{G₁}`, and the Mayer–Vietoris connecting homomorphism `connectingH0ToH1` is
nonzero. -/
theorem sharpness_connectingH0ToH1_ne_zero :
    InvariantsH0 (ZMod 3) Unit SignModThreeModule ≠
        InvariantsH0 (ZMod 3) (Multiplicative ℤ) SignModThreeModule +
          InvariantsH0 (ZMod 3) (Multiplicative ℤ) SignModThreeModule ∧
      connectingH0ToH1 (k := ZMod 3) (M := SignModThreeModule) freeGroupTwoDiagram
        ⟨⟨1⟩, fun _ => rfl⟩ ≠ 0 := by
  have htop : InvariantsH0 (ZMod 3) Unit SignModThreeModule = ⊤ :=
    invariantsH0_eq_top_of_trivial (fun _ _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [htop, invariantsH0_int_signModThree_eq_bot]
    intro hEq
    have hbot : (⊥ : Submodule (ZMod 3) SignModThreeModule) + ⊥ = ⊥ := bot_sup_eq _
    rw [hbot] at hEq
    have hmem : (⟨1⟩ : SignModThreeModule) ∈ (⊥ : Submodule (ZMod 3) SignModThreeModule) :=
      hEq ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact absurd (congrArg SignModThreeModule.val hmem) (by decide)
  · intro hzero
    obtain ⟨⟨m₀, m₁⟩, hm⟩ :=
      (exact_mvInvariantsDiff_connectingH0ToH1
        (k := ZMod 3) (M := SignModThreeModule) freeGroupTwoDiagram
        ⟨⟨1⟩, fun _ => rfl⟩).mp hzero
    let v₀ : SignModThreeModule := m₀.1
    have hv₀ : v₀ ∈ InvariantsH0 (ZMod 3) (Multiplicative ℤ) SignModThreeModule := m₀.2
    rw [invariantsH0_int_signModThree_eq_bot, Submodule.mem_bot] at hv₀
    let v₁ : SignModThreeModule := m₁.1
    have hv₁ : v₁ ∈ InvariantsH0 (ZMod 3) (Multiplicative ℤ) SignModThreeModule := m₁.2
    rw [invariantsH0_int_signModThree_eq_bot, Submodule.mem_bot] at hv₁
    have hval := congrArg (fun u => u.1.val) hm
    rw [coe_mvInvariantsDiff_apply] at hval
    change (v₀ - v₁).val = 1 at hval
    rw [hv₀, hv₁, sub_zero] at hval
    exact absurd hval (by decide)

/-- **Sharpness Counterexample (Amalgam Restriction Pair)**: when `M^{H₀} ≠ M^{G₀} + M^{G₁}`,
`mvResPairH1 : H¹(ℤ * ℤ, SignModThreeModule) → H¹(ℤ, SignModThreeModule)²` is **not** injective. -/
theorem sharpness_not_injective_mvResPairH1 :
    ¬ Function.Injective
        (mvResPairH1 (k := ZMod 3) (M := SignModThreeModule) freeGroupTwoDiagram) := by
  intro hinj
  let z := connectingH0ToH1 (k := ZMod 3) (M := SignModThreeModule) freeGroupTwoDiagram
    ⟨⟨1⟩, fun _ => rfl⟩
  have hz_ker : mvResPairH1 freeGroupTwoDiagram z = mvResPairH1 freeGroupTwoDiagram 0 := by
    rw [map_zero]
    exact (exact_connectingH0ToH1_mvResPairH1
      (k := ZMod 3) (M := SignModThreeModule) freeGroupTwoDiagram _).mpr ⟨_, rfl⟩
  exact sharpness_connectingH0ToH1_ne_zero.2 (hinj hz_ker)

/-- **Sharpness Counterexample (Subgroup Restriction-Pair Kernel Theorem)**: for
`H₁ = freeGroupTwoLeftSubgroup` and `H₂ = freeGroupTwoRightSubgroup` inside `Δ = FreeGroupTwo`,
`H₁ ⊔ H₂ = ⊤`, the invariant-sum hypothesis `M^{H₁ ⊓ H₂} ≤ M^{H₁} + M^{H₂}` fails on
`SignModThreeModule`, and `resPairSubgroup H₁ H₂` has a nonzero kernel. -/
theorem sharpness_not_injective_resPairSubgroup :
    freeGroupTwoLeftSubgroup ⊔ freeGroupTwoRightSubgroup = ⊤ ∧
      ¬ (InvariantsH0 (ZMod 3) ↥(freeGroupTwoLeftSubgroup ⊓ freeGroupTwoRightSubgroup)
          SignModThreeModule ≤
          InvariantsH0 (ZMod 3) freeGroupTwoLeftSubgroup SignModThreeModule +
            InvariantsH0 (ZMod 3) freeGroupTwoRightSubgroup SignModThreeModule) ∧
      ¬ Function.Injective
          (resPairSubgroup (k := ZMod 3) (M := SignModThreeModule)
            freeGroupTwoLeftSubgroup freeGroupTwoRightSubgroup) := by
  have hgen : freeGroupTwoLeftSubgroup ⊔ freeGroupTwoRightSubgroup = ⊤ :=
    sup_eq_top_of_subgroupAmalgam_surjective freeGroupTwo_bijective_subgroupAmalgamToAmbient.2
  have hbotSub : ∀ b : Bool,
      InvariantsH0 (ZMod 3) (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) b).range
        SignModThreeModule = ⊥ := by
    intro b
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [mem_invariantsH0_iff] at hx
    have h1 := congrArg SignModThreeModule.val
      (hx ⟨Monoid.PushoutI.of b (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩⟩)
    change (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) b (Multiplicative.ofAdd 1) • x).val =
      x.val at h1
    rw [SignModThreeModule.smul_freeGroupTwo_val, freeGroupTwoSignChar_of,
      signCharZMod3_ofAdd_one] at h1
    have hv3 : ∀ v : ZMod 3, ((-1 : (ZMod 3)ˣ) : ZMod 3) * v = v → v = 0 := by decide
    exact SignModThreeModule.ext (hv3 x.val h1)
  refine ⟨hgen, ?_, ?_⟩
  · have hL : InvariantsH0 (ZMod 3) freeGroupTwoLeftSubgroup SignModThreeModule = ⊥ :=
      hbotSub false
    have hR : InvariantsH0 (ZMod 3) freeGroupTwoRightSubgroup SignModThreeModule = ⊥ :=
      hbotSub true
    rw [hL, hR]
    intro hle
    have hbot : (⊥ : Submodule (ZMod 3) SignModThreeModule) + ⊥ = ⊥ := bot_sup_eq _
    rw [hbot] at hle
    have hmem : (⟨1⟩ : SignModThreeModule) ∈
        InvariantsH0 (ZMod 3) ↥(freeGroupTwoLeftSubgroup ⊓ freeGroupTwoRightSubgroup)
          SignModThreeModule := by
      rw [mem_invariantsH0_iff]
      intro ⟨γ, hγ⟩
      rw [freeGroupTwo_inf_eq_bot, Subgroup.mem_bot] at hγ
      subst hγ
      exact one_smul FreeGroupTwo (⟨1⟩ : SignModThreeModule)
    have hmem_bot := hle hmem
    rw [Submodule.mem_bot] at hmem_bot
    exact absurd (congrArg SignModThreeModule.val hmem_bot) (by decide)
  · intro hinj
    apply sharpness_not_injective_mvResPairH1
    intro z₁ z₂ hz
    apply hinj
    obtain ⟨c₁, rfl⟩ := mkH1_surjective z₁
    obtain ⟨c₂, rfl⟩ := mkH1_surjective z₂
    have hzL : resH1 (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) false) (mkH1 c₁) =
        resH1 (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) false) (mkH1 c₂) :=
      congrArg Prod.fst hz
    have hzR : resH1 (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) true) (mkH1 c₁) =
        resH1 (Monoid.PushoutI.of (φ := freeGroupTwoDiagram) true) (mkH1 c₂) :=
      congrArg Prod.snd hz
    rw [resH1_mkH1, resH1_mkH1, ← sub_eq_zero, ← map_sub, mkH1_eq_zero_iff,
      mem_oneCoboundary_iff] at hzL hzR
    obtain ⟨mL, hmL⟩ := hzL
    obtain ⟨mR, hmR⟩ := hzR
    ext1
    · change resH1 freeGroupTwoLeftSubgroup.subtype (mkH1 c₁) =
        resH1 freeGroupTwoLeftSubgroup.subtype (mkH1 c₂)
      rw [← sub_eq_zero, ← map_sub, ← map_sub, resH1_mkH1, mkH1_eq_zero_iff, mem_oneCoboundary_iff]
      exact ⟨mL, OneCocycle.ext (fun ⟨_, ⟨x, rfl⟩⟩ => congrArg (fun d => d x) hmL)⟩
    · change resH1 freeGroupTwoRightSubgroup.subtype (mkH1 c₁) =
        resH1 freeGroupTwoRightSubgroup.subtype (mkH1 c₂)
      rw [← sub_eq_zero, ← map_sub, ← map_sub, resH1_mkH1, mkH1_eq_zero_iff, mem_oneCoboundary_iff]
      exact ⟨mR, OneCocycle.ext (fun ⟨_, ⟨y, rfl⟩⟩ => congrArg (fun d => d y) hmR)⟩

end ConcreteWitnessesAndSharpness

end ModularityLifting.IharaCongruence.AmalgamatedCohomology
