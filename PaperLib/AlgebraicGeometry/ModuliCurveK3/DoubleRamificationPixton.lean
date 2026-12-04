module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.WittenKontsevich
public import PaperLib.AlgebraicGeometry.Moduli.PrestableStrata
public import PaperLib.Meta.Megatheorem
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double Ramification Cycles, Pixton's Strata Formula, and JPPZ Vanishing

This module formalizes Pixton's moduli-strata formula for the double ramification cycle
$\mathsf{DR}_g(A) = 2^{-g} \mathsf{P}_g^g(A)$ inside the decorated prestable graph space
`AlgebraicGeometry.StrataSpace g n` on $\overline{\mathcal{M}}_{g,n}$, following Janda,
Pandharipande, Pixton, and Zvonkine (2017), Hain (2013), and Clader and Janda (2018):

1. **Balanced ramification profiles and $\bmod\,r$ graph weightings**:
   `IsBalancedRamification`, `IsAdmissibleModWeighting`, `admissibleModWeightings`, global modular
   conservation `sum_mod_eq_zero_of_isAdmissibleModWeighting`, unique tree edge weightings on
   `twoVertexTreeGraph`, and Faulhaber loop sums on `selfLoopPrestableGraph`.
2. **Pixton's mixed-degree $\bmod\,r$ cycle `pixtonModCycle` and constant term `pixtonDrCycle`**:
   constructive orbit-stabilizer strata sum over stable pure-$\psi$ decorated graphs, explicit
   Lagrange polynomial interpolant `pixtonInterpPoly` over `r ∈ [M + 1, M + 2d + 1]`, uniqueness
   and evaluation identity `pixtonDrCycle_apply_eq_eval_zero`, and `doubleRamificationCycle`.
3. **Pure-$\psi$ tautological pairing `strataPsiPairing`, Hain's compact-type edge coefficient, and
   low-genus evaluations**:
   codimension-$0$ triviality `pixtonDrCycle_zero_codim`, Hain's separating-edge polynomial
   `hain_separating_edge_weight_poly`, `pixton_dr_polynomiality_hain`, the genus-$1$ two-point
   formula `dr1_two_point_witness`, and the genus-$0$ four-point WDVV vanishing witness.
4. **JPPZ and Clader--Janda published literature pillars**:
   `zagier_pixton_stratum_polynomiality`, `clader_janda_pixton_vanishing`,
   `jppz_zero_ramification_lambda_g_pairing`, and `@[megatheorem_corollary]
   jppz_double_ramification_formula`, paired with sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.IsBalancedRamification`, `AlgebraicGeometry.IsAdmissibleModWeighting`,
  `AlgebraicGeometry.admissibleModWeightings`, `AlgebraicGeometry.selfLoopFinGraph`,
  `AlgebraicGeometry.selfLoopPrestableGraph`
* `AlgebraicGeometry.pixtonDecorationWeight`, `AlgebraicGeometry.pixtonModCycle`,
  `AlgebraicGeometry.pixtonInterpPoly`, `AlgebraicGeometry.pixtonDrCycle`,
  `AlgebraicGeometry.doubleRamificationCycle`, `AlgebraicGeometry.strataPsiPairing`
* `AlgebraicGeometry.pixton_dr_polynomiality_hain`,
  `AlgebraicGeometry.zagier_pixton_stratum_polynomiality`,
  `AlgebraicGeometry.clader_janda_pixton_vanishing`,
  `AlgebraicGeometry.jppz_zero_ramification_lambda_g_pairing`,
  `AlgebraicGeometry.jppz_double_ramification_formula`
* `AlgebraicGeometry.dr1_two_point_witness`,
  `AlgebraicGeometry.pixton_balance_hypothesis_sharp`
-/

public section

open scoped BigOperators Nat Polynomial

namespace AlgebraicGeometry

open Finset Function TauCeti.DualGraph PaperLib.AlgebraicGeometry

/-! ### 1. Balanced Ramification Profiles and Admissible $\bmod\,r$ Weightings -/

section ModWeightings

/-- A ramification vector `A : Fin n → ℤ` is balanced if $\sum_{i=0}^{n-1} A_i = 0$. -/
@[expose]
def IsBalancedRamification {n : ℕ} (A : Fin n → ℤ) : Prop :=
  ∑ i : Fin n, A i = 0

/-- Unfolding characterization of `IsBalancedRamification`. -/
@[simp, grind =]
theorem isBalancedRamification_iff {n : ℕ} (A : Fin n → ℤ) :
    IsBalancedRamification A ↔ ∑ i : Fin n, A i = 0 := Iff.rfl

/-- The zero ramification profile is balanced. -/
theorem isBalancedRamification_zero (n : ℕ) : IsBalancedRamification (0 : Fin n → ℤ) := by
  simp [IsBalancedRamification]

/-- Any two-point opposite ramification vector `![a, -a]` is balanced. -/
theorem isBalancedRamification_twoPoint (a : ℤ) : IsBalancedRamification ![a, -a] := by
  simp [IsBalancedRamification]

/-- Total absolute ramification norm $M(A) := \sum_{i=0}^{n-1} |A_i| \in \mathbb{N}$, serving as
the threshold $r > M(A)$ above which tree and Ehrhart weightings stabilize to polynomials in $r$. -/
@[expose]
def ramificationNorm {n : ℕ} (A : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (A i).natAbs

/-- Unfolding equation for `ramificationNorm`. -/
@[simp, grind =]
theorem ramificationNorm_def {n : ℕ} (A : Fin n → ℤ) :
    ramificationNorm A = ∑ i : Fin n, (A i).natAbs := rfl

/-- The ramification norm of the zero vector vanishes. -/
theorem ramificationNorm_zero (n : ℕ) : ramificationNorm (0 : Fin n → ℤ) = 0 := by
  simp [ramificationNorm]

/-- An **admissible $\bmod\,r$ weighting** on a canonical finite dual graph
`G : FinDualGraph nv ne n` for ramification vector `A : Fin n → ℤ` assigns residues
`w : Fin ne × Fin 2 → Fin r` such that:
1. $w(e, 0) + w(e, 1) \equiv 0 \pmod r$ on every edge $e$, and
2. at every vertex $v$, the sum of incident half-edge weights plus marked-leg weights $A_a$ is
   congruent to $0 \pmod r$. -/
@[expose]
def IsAdmissibleModWeighting {nv ne n : ℕ} (G : FinDualGraph nv ne n) (r : ℕ)
    (A : Fin n → ℤ) (w : Fin ne × Fin 2 → Fin r) : Prop :=
  (∀ e : Fin ne, ((w (e, 0) : ℕ) + (w (e, 1) : ℕ)) % r = 0) ∧
    ∀ v : Fin nv,
      (((∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          ((w h : ℕ) : ℤ)) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ G.marking a = v), A a) % (r : ℤ)) = 0

instance instDecidablePredIsAdmissibleModWeighting {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (r : ℕ) (A : Fin n → ℤ) : DecidablePred (IsAdmissibleModWeighting G r A) := by
  intro w
  unfold IsAdmissibleModWeighting
  infer_instance

/-- Finite set $W_{G,r}(A)$ of all admissible $\bmod\,r$ weightings on `G`. -/
def admissibleModWeightings {nv ne n : ℕ} (G : FinDualGraph nv ne n) (r : ℕ) (A : Fin n → ℤ) :
    Finset (Fin ne × Fin 2 → Fin r) :=
  Finset.univ.filter (IsAdmissibleModWeighting G r A)

/-- Membership in `admissibleModWeightings G r A`. -/
@[simp, grind =]
theorem mem_admissibleModWeightings_iff {nv ne n : ℕ} {G : FinDualGraph nv ne n} {r : ℕ}
    {A : Fin n → ℤ} {w : Fin ne × Fin 2 → Fin r} :
    w ∈ admissibleModWeightings G r A ↔ IsAdmissibleModWeighting G r A w :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))

/-- Global modular balance: if `G` admits an admissible $\bmod\,r$ weighting for `A`, then
$(\sum_i A_i) \equiv 0 \pmod r$. -/
theorem sum_mod_eq_zero_of_isAdmissibleModWeighting {nv ne n : ℕ} {G : FinDualGraph nv ne n}
    {r : ℕ} {A : Fin n → ℤ} {w : Fin ne × Fin 2 → Fin r}
    (hw : IsAdmissibleModWeighting G r A w) :
    (∑ i : Fin n, A i) % (r : ℤ) = 0 := by
  have hvd : ∀ v : Fin nv, (r : ℤ) ∣
      ((∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          ((w h : ℕ) : ℤ)) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ G.marking a = v), A a) :=
    fun v ↦ Int.dvd_of_emod_eq_zero (hw.2 v)
  have hsum_dvd : (r : ℤ) ∣ ∑ v : Fin nv,
      ((∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          ((w h : ℕ) : ℤ)) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ G.marking a = v), A a) :=
    Finset.dvd_sum fun v _ ↦ hvd v
  rw [Finset.sum_add_distrib] at hsum_dvd
  have h_he : (∑ v : Fin nv,
      ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
        ((w h : ℕ) : ℤ)) = ∑ h : Fin ne × Fin 2, ((w h : ℕ) : ℤ) := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin ne × Fin 2)))
      (t := (Finset.univ : Finset (Fin nv))) (g := fun h ↦ G.endpoint h.1 h.2)
      (fun _ _ ↦ Finset.mem_univ _) (fun h ↦ ((w h : ℕ) : ℤ)))
  have h_mk : (∑ v : Fin nv,
      ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ G.marking a = v), A a) = ∑ a : Fin n, A a := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin nv))) (g := G.marking)
      (fun _ _ ↦ Finset.mem_univ _) A)
  rw [h_he, h_mk] at hsum_dvd
  have hedge_dvd : (r : ℤ) ∣ ∑ h : Fin ne × Fin 2, ((w h : ℕ) : ℤ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.dvd_sum fun e _ ↦ ?_
    rw [Fin.sum_univ_two]
    have he := Nat.dvd_of_mod_eq_zero (hw.1 e)
    exact_mod_cast he
  have hA_dvd : (r : ℤ) ∣ ∑ a : Fin n, A a := (dvd_add_right hedge_dvd).mp hsum_dvd
  exact Int.emod_eq_zero_of_dvd hA_dvd

/-- On any $0$-edge graph `trivialPrestableGraph g n`, for balanced `A`, there is a unique
admissible $\bmod\,r$ weighting (`Fin.elim0 ∘ Prod.fst`). -/
theorem admissibleModWeightings_trivialPrestableGraph {g n r : ℕ}
    {A : Fin n → ℤ} (hA : IsBalancedRamification A) :
    admissibleModWeightings (trivialPrestableGraph g n).graph r A =
      {fun h ↦ Fin.elim0 h.1} := by
  ext w
  rw [mem_admissibleModWeightings_iff, Finset.mem_singleton]
  constructor
  · intro _
    ext ⟨e, _⟩
    exact Fin.elim0 e
  · rintro rfl
    refine ⟨fun e ↦ Fin.elim0 e, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    have hemp : (Finset.univ.filter fun h : Fin 0 × Fin 2 ↦
        (trivialPrestableGraph g n).graph.endpoint h.1 h.2 = 0) = ∅ := by
      ext ⟨e, _⟩; exact Fin.elim0 e
    have hmk : (Finset.univ.filter fun a : Fin n ↦
        (trivialPrestableGraph g n).graph.marking a = 0) = Finset.univ := by
      ext a; change a ∈ Finset.univ.filter (fun _ : Fin n ↦ (0 : Fin 1) = 0) ↔ _; simp
    rw [hemp, hmk, Finset.sum_empty, zero_add, hA, Int.zero_emod]

private lemma eq_of_sub_emod_eq_zero {r x y : ℕ} (hx : x < r) (hy : y < r)
    (h : ((x : ℤ) - (y : ℤ)) % (r : ℤ) = 0) : x = y := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
  have hxr : (x : ℤ) < r := by exact_mod_cast hx
  have hyr : (y : ℤ) < r := by exact_mod_cast hy
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma eq_mod_sub_of_add_emod_eq_zero {r x y : ℕ} (hx : x < r) (hy : y < r)
    (h : ((x : ℤ) + (y : ℤ)) % (r : ℤ) = 0) : x = (r - y) % r := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg x
  have hxr : (x : ℤ) < r := by exact_mod_cast hx
  have hyr : (y : ℤ) < r := by exact_mod_cast hy
  by_cases hy0 : y = 0
  · subst hy0
    simp only [Nat.cast_zero, add_zero, tsub_zero, Nat.mod_self] at hk ⊢
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · rw [Nat.mod_eq_of_lt (by omega : r - y < r)]
    have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast Nat.pos_of_ne_zero hy0
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    omega

/-- **Hain's separating-edge polynomial identity** on `twoVertexTreeGraph n I₁`: for balanced `A`
and every modulus `r > ramificationNorm A`, there is a unique admissible $\bmod\,r$ weighting `w`
on `twoVertexTreeGraph n I₁`, and its half-edge product $(w(0,0) : \mathbb{Q})(w(0,1) : \mathbb{Q})$
agrees with $|a_{I_1}| r - a_{I_1}^2$, whose $r = 0$ constant term is $-a_{I_1}^2$. -/
theorem hain_separating_edge_weight_poly {n : ℕ} (I₁ : Finset (Fin n)) {A : Fin n → ℤ}
    (hA : IsBalancedRamification A) {r : ℕ} (hr : ramificationNorm A < r) :
    let aS : ℤ := ∑ i ∈ I₁, A i
    let P : ℚ[X] := Polynomial.C ((aS.natAbs : ℕ) : ℚ) * Polynomial.X -
      Polynomial.C ((aS : ℚ) ^ 2)
    (∑ w ∈ admissibleModWeightings (twoVertexTreeGraph n I₁).graph r A,
        ((w (0, 0) : ℕ) : ℚ) * ((w (0, 1) : ℕ) : ℚ)) = P.eval (r : ℚ) ∧
      P.eval 0 = -((aS : ℚ) ^ 2) := by
  intro aS P
  have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have haS_lt : aS.natAbs < r := by
    have hle : aS.natAbs ≤ ∑ i ∈ I₁, (A i).natAbs := by
      simpa [aS] using Int.natAbs_sum_le I₁ A
    have hsub : ∑ i ∈ I₁, (A i).natAbs ≤ ramificationNorm A :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  have hmk0 : (Finset.univ.filter fun a : Fin n ↦
      (twoVertexTreeGraph n I₁).graph.marking a = 0) = I₁ := by
    ext a
    change a ∈ Finset.univ.filter (fun x : Fin n ↦ (if x ∈ I₁ then (0 : Fin 2) else 1) = 0) ↔
      a ∈ I₁
    by_cases ha : a ∈ I₁ <;> simp [ha]
  have hhe0 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
      (twoVertexTreeGraph n I₁).graph.endpoint h.1 h.2 = 0) = {(0, 0)} := by
    ext ⟨e, j⟩
    change (e, j) ∈ Finset.univ.filter (fun x : Fin 1 × Fin 2 ↦ x.2 = (0 : Fin 2)) ↔
      (e, j) ∈ ({(0, 0)} : Finset (Fin 1 × Fin 2))
    fin_cases e; fin_cases j <;> simp
  have hhe1 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
      (twoVertexTreeGraph n I₁).graph.endpoint h.1 h.2 = 1) = {(0, 1)} := by
    ext ⟨e, j⟩
    change (e, j) ∈ Finset.univ.filter (fun x : Fin 1 × Fin 2 ↦ x.2 = (1 : Fin 2)) ↔
      (e, j) ∈ ({(0, 1)} : Finset (Fin 1 × Fin 2))
    fin_cases e; fin_cases j <;> simp
  have hmk1 : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦
      (twoVertexTreeGraph n I₁).graph.marking a = 1), A a = -aS := by
    have hpart : (∑ a ∈ I₁, A a) + (∑ a ∈ I₁ᶜ, A a) = ∑ a : Fin n, A a :=
      Finset.sum_add_sum_compl I₁ A
    have hflt : (Finset.univ.filter fun a : Fin n ↦
        (twoVertexTreeGraph n I₁).graph.marking a = 1) = I₁ᶜ := by
      ext a
      change a ∈ Finset.univ.filter (fun x : Fin n ↦ (if x ∈ I₁ then (0 : Fin 2) else 1) = 1) ↔
        a ∈ I₁ᶜ
      by_cases ha : a ∈ I₁ <;> simp [ha]
    rw [hflt]
    linarith [hA.symm.trans hpart.symm]
  let w0_nat : ℕ := if 0 ≤ aS then (r - aS.natAbs) % r else aS.natAbs
  let w1_nat : ℕ := if 0 ≤ aS then aS.natAbs else (r - aS.natAbs) % r
  have hw0_lt : w0_nat < r := by
    dsimp [w0_nat]; split_ifs <;> [exact Nat.mod_lt _ hr_pos; exact haS_lt]
  have hw1_lt : w1_nat < r := by
    dsimp [w1_nat]; split_ifs <;> [exact haS_lt; exact Nat.mod_lt _ hr_pos]
  let wStar : Fin 1 × Fin 2 → Fin r := fun ⟨_, j⟩ ↦
    if j = 0 then ⟨w0_nat, hw0_lt⟩ else ⟨w1_nat, hw1_lt⟩
  have huniq : admissibleModWeightings (twoVertexTreeGraph n I₁).graph r A = {wStar} := by
    ext w
    rw [mem_admissibleModWeightings_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hvert⟩
      have hv0 := hvert 0
      rw [hhe0, hmk0, Finset.sum_singleton, show (∑ a ∈ I₁, A a) = aS from rfl] at hv0
      have hv1 := hvert 1
      rw [hhe1, hmk1, Finset.sum_singleton] at hv1
      have hw0_eq : (w (0, 0) : ℕ) = w0_nat := by
        have hlt := (w (0, 0)).isLt
        dsimp [w0_nat]
        split_ifs with hnonneg
        · have haS_eq : aS = (aS.natAbs : ℤ) := Int.eq_natAbs_of_nonneg hnonneg
          rw [haS_eq] at hv0
          exact eq_mod_sub_of_add_emod_eq_zero hlt haS_lt hv0
        · have haS_eq : aS = -(aS.natAbs : ℤ) := by omega
          rw [haS_eq, ← sub_eq_add_neg] at hv0
          exact eq_of_sub_emod_eq_zero hlt haS_lt hv0
      have hw1_eq : (w (0, 1) : ℕ) = w1_nat := by
        have hlt := (w (0, 1)).isLt
        dsimp [w1_nat]
        split_ifs with hnonneg
        · have haS_eq : aS = (aS.natAbs : ℤ) := Int.eq_natAbs_of_nonneg hnonneg
          rw [haS_eq, ← sub_eq_add_neg] at hv1
          exact eq_of_sub_emod_eq_zero hlt haS_lt hv1
        · have haS_eq : aS = -(aS.natAbs : ℤ) := by omega
          rw [haS_eq, neg_neg] at hv1
          exact eq_mod_sub_of_add_emod_eq_zero hlt haS_lt hv1
      ext ⟨e, j⟩
      fin_cases e; fin_cases j
      · change ((w (0, 0) : ℕ)) = w0_nat; exact hw0_eq
      · change ((w (0, 1) : ℕ)) = w1_nat; exact hw1_eq
    · rintro rfl
      refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
      · fin_cases e
        change (w0_nat + w1_nat) % r = 0
        dsimp [w0_nat, w1_nat]
        by_cases hz : aS.natAbs = 0
        · simp [hz]
        · split_ifs <;>
            [rw [Nat.mod_eq_of_lt (by omega : r - aS.natAbs < r), Nat.sub_add_cancel (by omega),
              Nat.mod_self];
             rw [Nat.mod_eq_of_lt (by omega : r - aS.natAbs < r), Nat.add_sub_cancel' (by omega),
              Nat.mod_self]]
      · rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1) with rfl | rfl
        · rw [hhe0, hmk0, Finset.sum_singleton]
          change (((w0_nat : ℤ) + aS) % (r : ℤ)) = 0
          dsimp [w0_nat]
          split_ifs with hnonneg
          · have haS_eq : aS = (aS.natAbs : ℤ) := Int.eq_natAbs_of_nonneg hnonneg
            rw [haS_eq, Int.natAbs_natCast]
            by_cases hz : aS.natAbs = 0
            · simp [hz]
            · rw [Nat.mod_eq_of_lt (by omega : r - aS.natAbs < r)]
              have hsum : ((r - aS.natAbs : ℕ) : ℤ) + (aS.natAbs : ℤ) = (r : ℤ) := by omega
              rw [hsum, Int.emod_self]
          · have haS_eq : aS = -(aS.natAbs : ℤ) := by omega
            rw [haS_eq, Int.natAbs_neg, Int.natAbs_natCast]; simp
        · rw [hhe1, hmk1, Finset.sum_singleton]
          change (((w1_nat : ℤ) + -aS) % (r : ℤ)) = 0
          dsimp [w1_nat]
          split_ifs with hnonneg
          · have haS_eq : aS = (aS.natAbs : ℤ) := Int.eq_natAbs_of_nonneg hnonneg
            rw [haS_eq, Int.natAbs_natCast]; simp
          · have haS_eq : aS = -(aS.natAbs : ℤ) := by omega
            rw [haS_eq, neg_neg, Int.natAbs_neg, Int.natAbs_natCast]
            have hz : aS.natAbs ≠ 0 := by omega
            rw [Nat.mod_eq_of_lt (by omega : r - aS.natAbs < r)]
            have hsum : ((r - aS.natAbs : ℕ) : ℤ) + (aS.natAbs : ℤ) = (r : ℤ) := by omega
            rw [hsum, Int.emod_self]
  refine ⟨?_, by simp [P]⟩
  rw [huniq, Finset.sum_singleton]
  have hprod : ((w0_nat : ℚ) * (w1_nat : ℚ)) =
      ((aS.natAbs : ℕ) : ℚ) * (r : ℚ) - (aS : ℚ) ^ 2 := by
    have hsq : ((aS.natAbs : ℕ) : ℚ) ^ 2 = (aS : ℚ) ^ 2 := by
      have h := congrArg (Int.cast (R := ℚ)) (Int.natAbs_pow_two aS)
      simpa only [Int.cast_pow, Int.cast_natCast] using h
    rw [← hsq]
    by_cases hz : aS.natAbs = 0
    · simp [w0_nat, w1_nat, hz]
    · have hmod : (r - aS.natAbs) % r = r - aS.natAbs := Nat.mod_eq_of_lt (by omega)
      have hcast : ((r - aS.natAbs : ℕ) : ℚ) = (r : ℚ) - ((aS.natAbs : ℕ) : ℚ) :=
        Nat.cast_sub (by omega)
      dsimp [w0_nat, w1_nat]
      split_ifs <;> { rw [hmod, hcast]; ring }
  simpa [wStar, P] using hprod

/-- Canonical $1$-vertex, $1$-self-loop dual graph of vertex genus `g₀` (`arithmeticGenus = g₀ + 1`,
`firstBetti = 1`). -/
def selfLoopFinGraph (g₀ n : ℕ) : FinDualGraph 1 1 n where
  vertexPos := Nat.zero_lt_one
  endpoint _ _ := 0
  genus _ := g₀
  marking _ := 0
  connected v w := by rw [Subsingleton.elim v w]

/-- Undecorated prestable graph on `selfLoopFinGraph g₀ n` of arithmetic genus `g₀ + 1`. -/
abbrev selfLoopPrestableGraph (g₀ n : ℕ) : DecoratedPrestableGraph (g₀ + 1) n where
  nv := 1
  ne := 1
  graph := selfLoopFinGraph g₀ n
  arithmeticGenus_eq := by simp [selfLoopFinGraph, arithmeticGenus_def, firstBetti_def]
  decoration := 0

/-- Exact Faulhaber evaluation of the self-loop weighting sum: for balanced `A` and `1 ≤ r`,
$\sum_{w \in W_{\Gamma_{\mathrm{loop}}, r}(A)} w(0,0) w(0,1) = \frac{r(r^2 - 1)}{6}$. -/
theorem sum_selfLoop_weight_prod {g₀ n r : ℕ} (hr : 1 ≤ r) {A : Fin n → ℤ}
    (hA : IsBalancedRamification A) :
    (∑ w ∈ admissibleModWeightings (selfLoopFinGraph g₀ n) r A,
      ((w (0, 0) : ℕ) : ℚ) * ((w (0, 1) : ℕ) : ℚ)) =
      (r : ℚ) * ((r : ℚ) ^ 2 - 1) / 6 := by
  let mkW : Fin r → (Fin 1 × Fin 2 → Fin r) := fun k ⟨_, j⟩ ↦
    if j = 0 then k else ⟨(r - k.1) % r, Nat.mod_lt _ (by omega)⟩
  have hbij : ∑ w ∈ admissibleModWeightings (selfLoopFinGraph g₀ n) r A,
      ((w (0, 0) : ℕ) : ℚ) * ((w (0, 1) : ℕ) : ℚ) =
      ∑ k ∈ Finset.range r, (k : ℚ) * ((r : ℚ) - (k : ℚ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℚ) * ((r : ℚ) - (k : ℚ))) r]
    symm
    refine Finset.sum_bij (fun k _ ↦ mkW k) ?_ ?_ ?_ ?_
    · intro k _
      rw [mem_admissibleModWeightings_iff]
      refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
      · fin_cases e
        change (k.1 + (r - k.1) % r) % r = 0
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · rw [Nat.mod_eq_of_lt (by omega : r - k.1 < r), Nat.add_sub_cancel' (by omega),
            Nat.mod_self]
      · have hv : v = 0 := Subsingleton.elim v 0
        subst hv
        have hhe : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
            (selfLoopFinGraph g₀ n).endpoint h.1 h.2 = 0) = Finset.univ := by
          ext; simp [selfLoopFinGraph]
        have hmk : (Finset.univ.filter fun a : Fin n ↦
            (selfLoopFinGraph g₀ n).marking a = 0) = Finset.univ := by
          ext; simp [selfLoopFinGraph]
        rw [hhe, hmk, hA, add_zero, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
        change (((k.1 : ℤ) + (((r - k.1) % r : ℕ) : ℤ)) % (r : ℤ)) = 0
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · rw [Nat.mod_eq_of_lt (by omega : r - k.1 < r)]
          have hsum : (k.1 : ℤ) + ((r - k.1 : ℕ) : ℤ) = (r : ℤ) := by omega
          rw [hsum, Int.emod_self]
    · intro k₁ _ k₂ _ heq
      have h0 := congrFun heq (0, 0)
      simpa [mkW] using h0
    · intro w hw
      rw [mem_admissibleModWeightings_iff] at hw
      refine ⟨w (0, 0), Finset.mem_univ _, ?_⟩
      ext ⟨e, j⟩
      fin_cases e; fin_cases j
      · rfl
      · change ((if (1 : Fin 2) = 0 then w (0, 0) else
            ⟨(r - (w (0, 0) : ℕ)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) : ℕ) = (w (0, 1) : ℕ)
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        dsimp only
        have he0 : (((w (0, 1) : ℕ) : ℤ) + ((w (0, 0) : ℕ) : ℤ)) % (r : ℤ) = 0 := by
          have hnat := hw.1 0
          rw [add_comm] at hnat
          exact_mod_cast hnat
        exact (eq_mod_sub_of_add_emod_eq_zero (w (0, 1)).isLt (w (0, 0)).isLt he0).symm
    · intro k _
      simp only [mkW, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · rw [Nat.mod_eq_of_lt (by omega : r - k.1 < r), Nat.cast_sub (by omega)]
  rw [hbij]
  clear hbij mkW hA A
  have hgauss : ∀ t : ℕ, ∑ k ∈ Finset.range t, (k : ℚ) = (t : ℚ) * ((t : ℚ) - 1) / 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [Finset.sum_range_succ, iht]; push_cast; ring
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have ih' := ih (by omega)
      rw [Finset.sum_range_succ]
      have hinner : ∑ k ∈ Finset.range m, (k : ℚ) * (((m + 1 : ℕ) : ℚ) - (k : ℚ)) =
          (∑ k ∈ Finset.range m, (k : ℚ) * ((m : ℚ) - (k : ℚ))) +
            ∑ k ∈ Finset.range m, (k : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [hinner, ih', hgauss m]
      push_cast
      ring

end ModWeightings

/-! ### 2. Pixton's Mixed-Degree $\bmod\,r$ Cycle and Constant-Term Cycle `pixtonDrCycle` -/

section PixtonCycleConstruction

/-- Rational Taylor coefficient of a pure-$\psi$ `MonomialDecoration nv ne n` under weighting `w`
and ramification vector `A` in Pixton's exponential product
$\prod_{i=1}^n \exp(A_i^2 \psi_i)
\prod_e \frac{1 - \exp(-w(e,0)w(e,1)(\psi_{(e,0)}+\psi_{(e,1)}))}{\psi_{(e,0)}+\psi_{(e,1)}}$. -/
def pixtonDecorationWeight {nv ne n : ℕ} (r : ℕ) (A : Fin n → ℤ)
    (w : Fin ne × Fin 2 → Fin r) (dec : MonomialDecoration nv ne n) : ℚ :=
  (∏ a : Fin n, (((A a : ℚ) ^ 2) ^ dec.psiLeg a) / (((dec.psiLeg a)! : ℕ) : ℚ)) *
    ∏ e : Fin ne,
      let c0 := dec.psiHalfEdge (e, 0)
      let c1 := dec.psiHalfEdge (e, 1)
      let m := c0 + c1
      let we : ℚ := ((w (e, 0) : ℕ) : ℚ) * ((w (e, 1) : ℕ) : ℚ)
      ((-1 : ℚ) ^ m) * (Nat.choose m c0 : ℚ) * (we ^ (m + 1)) / (((m + 1)! : ℕ) : ℚ)

/-- At `dec = 0` on a `0`-edge graph, `pixtonDecorationWeight` equals `1`. -/
@[simp]
theorem pixtonDecorationWeight_zero_no_edges {nv n r : ℕ} (A : Fin n → ℤ)
    (w : Fin 0 × Fin 2 → Fin r) :
    pixtonDecorationWeight r A w (0 : MonomialDecoration nv 0 n) = 1 := by
  simp [pixtonDecorationWeight]

private noncomputable def purePsiDecorations (nv ne n m : ℕ) :
    Finset (MonomialDecoration nv ne n) := by
  classical
  exact (Finset.piAntidiag (Finset.univ : Finset ((Fin ne × Fin 2) ⊕ Fin n)) m).image fun f ↦
    { kappa := 0
      psiHalfEdge := fun h ↦ f (.inl h)
      psiLeg := fun a ↦ f (.inr a) }

@[reducible]
private def isConnectedRaw {nv ne : ℕ} (ep : Fin ne → Fin 2 → Fin nv) : Prop :=
  ∀ v w : Fin nv, Relation.ReflTransGen
    (fun x y ↦ ∃ e : Fin ne, (ep e 0 = x ∧ ep e 1 = y) ∨ (ep e 0 = y ∧ ep e 1 = x)) v w

private noncomputable def labeledStableFinGraphs (nv ne g n : ℕ) :
    Finset (FinDualGraph nv ne n) := by
  classical
  by_cases hnv : 0 < nv
  · exact ((Finset.univ : Finset ((Fin ne → Fin 2 → Fin nv) × (Fin nv → Fin (g + 1)) ×
        (Fin n → Fin nv))).biUnion fun t ↦
        if hc : isConnectedRaw t.1 then
          {FinDualGraph.mk hnv t.1 (fun v ↦ (t.2.1 v).1) t.2.2 hc}
        else ∅).filter fun G ↦
        G.toDualGraph.arithmeticGenus = g ∧ G.toDualGraph.IsStable
  · exact ∅

/-- **Pixton's mixed-degree $\bmod\,r$ cycle**
$\mathsf{P}_g^{d,r}(A) \in \mathrm{StrataSpace}\;g\;n$ in codimension `d` for modulus `r`, summed
over all stable $(g, n)$-graphs of edge count `ne ≤ d` weighted by orbit-stabilizer symmetry factor
`(nv! * ne! * 2^ne)⁻¹ * r^{-h¹(G)}`. -/
noncomputable def pixtonModCycle (g n d r : ℕ) (A : Fin n → ℤ) : StrataSpace g n :=
  if 2 < 2 * g + n ∧ 1 ≤ r then
    ∑ nv ∈ Finset.Icc 1 (2 * g + n),
      ∑ ne ∈ Finset.range (d + 1),
        (((nv ! * ne ! * 2 ^ ne : ℕ) : ℚ)⁻¹) •
          ∑ G ∈ labeledStableFinGraphs nv ne g n,
            if hg : G.toDualGraph.arithmeticGenus = g then
              (((r : ℚ) ^ G.toDualGraph.firstBetti)⁻¹) •
                ∑ w ∈ admissibleModWeightings G r A,
                  ∑ dec ∈ purePsiDecorations nv ne n (d - ne),
                    pixtonDecorationWeight r A w dec •
                      stratumBasis (DecoratedStratum.mk ⟨nv, ne, G, hg, dec⟩)
            else 0
  else 0

/-- Canonical Lagrange polynomial interpolant in $\mathbb{Q}[X]$ for the stratum coefficient
`pixtonModCycle g n d r A s`, interpolating at the `2d + 1` integer nodes
`r ∈ [ramificationNorm A + 1, ramificationNorm A + 2d + 1]`. -/
noncomputable def pixtonInterpPoly (g n d : ℕ) (A : Fin n → ℤ) (s : DecoratedStratum g n) : ℚ[X] :=
  let M := ramificationNorm A
  Lagrange.interpolate (Finset.Icc (M + 1) (M + 2 * d + 1)) (fun r : ℕ ↦ (r : ℚ))
    (fun r : ℕ ↦ pixtonModCycle g n d r A s)

/-- Finite support envelope of all stable pure-$\psi$ codimension-$d$ strata in
`StrataSpace g n`. -/
noncomputable def stablePurePsiStrata (g n d : ℕ) : Finset (DecoratedStratum g n) := by
  classical
  exact (Finset.Icc 1 (2 * g + n)).biUnion fun nv ↦
    (Finset.range (d + 1)).biUnion fun ne ↦
      (labeledStableFinGraphs nv ne g n).biUnion fun G ↦
        if hg : G.toDualGraph.arithmeticGenus = g then
          (purePsiDecorations nv ne n (d - ne)).image fun dec ↦
            DecoratedStratum.mk ⟨nv, ne, G, hg, dec⟩
        else ∅

/-- **Pixton's tautological strata element** $\mathsf{P}_g^d(A) \in \mathrm{StrataSpace}\;g\;n$,
defined constructively as the `r = 0` constant term of `pixtonInterpPoly g n d A`. -/
noncomputable def pixtonDrCycle (g n d : ℕ) (A : Fin n → ℤ) : StrataSpace g n :=
  if 2 < 2 * g + n then
    ∑ s ∈ stablePurePsiStrata g n d,
      ((pixtonInterpPoly g n d A s).eval 0) • stratumBasis s
  else 0

/-- **Double ramification cycle** $\mathsf{DR}_g(A) := 2^{-g} \mathsf{P}_g^g(A) \in
\mathrm{StrataSpace}\;g\;n$ in codimension `g` (Janda--Pandharipande--Pixton--Zvonkine 2017,
Theorem 1). -/
@[expose]
noncomputable def doubleRamificationCycle (g n : ℕ) (A : Fin n → ℤ) : StrataSpace g n :=
  (((2 : ℚ) ^ g)⁻¹) • pixtonDrCycle g n g A

/-- Unfolding equation for `doubleRamificationCycle`. -/
@[simp, grind =]
theorem doubleRamificationCycle_def (g n : ℕ) (A : Fin n → ℤ) :
    doubleRamificationCycle g n A = (((2 : ℚ) ^ g)⁻¹) • pixtonDrCycle g n g A := rfl

private theorem pixtonModCycle_apply_eq_zero_of_notMem {g n d r : ℕ} {A : Fin n → ℤ}
    {s : DecoratedStratum g n} (hs : s ∉ stablePurePsiStrata g n d) :
    pixtonModCycle g n d r A s = 0 := by
  classical
  change Finsupp.lapply (R := ℚ) s (pixtonModCycle g n d r A) = 0
  unfold pixtonModCycle
  split_ifs with hcond
  · simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun nv hnv ↦ ?_
    refine Finset.sum_eq_zero fun ne hne ↦ ?_
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun G hG ↦ ?_
    split_ifs with hg
    · simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul]
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun dec hdec ↦ ?_
      have hne_s : DecoratedStratum.mk ⟨nv, ne, G, hg, dec⟩ ≠ s := by
        intro heq
        apply hs
        unfold stablePurePsiStrata
        rw [Finset.mem_biUnion]; refine ⟨nv, hnv, ?_⟩
        rw [Finset.mem_biUnion]; refine ⟨ne, hne, ?_⟩
        rw [Finset.mem_biUnion]; refine ⟨G, hG, ?_⟩
        rw [dite_eq_left hg, Finset.mem_image]
        exact ⟨dec, hdec, heq⟩
      rw [stratumBasis_def, Finsupp.single_apply, ite_eq_right hne_s, mul_zero]
    · simp
  · simp

/-- **Lagrange uniqueness for `pixtonInterpPoly`**: if a polynomial `q : ℚ[X]` of degree at most
`2 * d` agrees with `pixtonModCycle g n d r A s` for every `r > ramificationNorm A`, then
`pixtonInterpPoly g n d A s = q`. -/
theorem pixtonInterpPoly_eq_of_forall_gt {g n d : ℕ} {A : Fin n → ℤ}
    {s : DecoratedStratum g n} {q : ℚ[X]} (hdeg : q.natDegree ≤ 2 * d)
    (heval : ∀ r : ℕ, ramificationNorm A < r → q.eval (r : ℚ) = pixtonModCycle g n d r A s) :
    pixtonInterpPoly g n d A s = q := by
  unfold pixtonInterpPoly
  let M := ramificationNorm A
  let nodes := Finset.Icc (M + 1) (M + 2 * d + 1)
  have hcard : nodes.card = 2 * d + 1 := by
    simp [nodes, Nat.card_Icc]
    omega
  have hinj : Set.InjOn (fun r : ℕ ↦ (r : ℚ)) nodes :=
    fun _ _ _ _ h ↦ Nat.cast_injective h
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq nodes hinj
  · exact Lagrange.degree_interpolate_lt _ hinj
  · rw [hcard]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  · intro r hr
    have hgt : M < r := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    rw [Lagrange.eval_interpolate_at_node _ hinj hr, heval r hgt]

/-- **Evaluation of `pixtonDrCycle` via polynomial specialization at `r = 0`**: whenever `2 < 2g+n`
and `q : ℚ[X]` of degree `≤ 2 * d` agrees with `pixtonModCycle g n d r A s` for all
`r > ramificationNorm A`, `(pixtonDrCycle g n d A) s = q.eval 0`. -/
theorem pixtonDrCycle_apply_eq_eval_zero {g n d : ℕ} (hstab : 2 < 2 * g + n)
    {A : Fin n → ℤ} {s : DecoratedStratum g n} {q : ℚ[X]} (hdeg : q.natDegree ≤ 2 * d)
    (heval : ∀ r : ℕ, ramificationNorm A < r → q.eval (r : ℚ) = pixtonModCycle g n d r A s) :
    pixtonDrCycle g n d A s = q.eval 0 := by
  classical
  have hpoly := pixtonInterpPoly_eq_of_forall_gt hdeg heval
  change Finsupp.lapply (R := ℚ) s (pixtonDrCycle g n d A) = q.eval 0
  rw [pixtonDrCycle, ite_eq_left hstab]
  simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul]
  by_cases hs : s ∈ stablePurePsiStrata g n d
  · rw [Finset.sum_eq_single s]
    · simp [stratumBasis_def, hpoly]
    · intro t _ hts
      simp [stratumBasis_def, Finsupp.single_eq_of_ne (Ne.symm hts)]
    · intro hnot; exact absurd hs hnot
  · rw [Finset.sum_eq_zero]
    · symm
      have hzero : q = 0 := by
        rw [← hpoly]
        apply pixtonInterpPoly_eq_of_forall_gt (by simp)
        intro r _
        simp [pixtonModCycle_apply_eq_zero_of_notMem hs]
      simp [hzero]
    · intro t ht
      have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
      simp [stratumBasis_def, Finsupp.single_eq_of_ne (Ne.symm hts)]

/-- In codimension `0`, for every stable `(g, n)` (`2 < 2 * g + n`) and balanced `A`,
`pixtonDrCycle g n 0 A` equals `stratumBasis (.mk (trivialPrestableGraph g n))`
(in particular $\mathsf{P}_0^0(A) = [\overline{\mathcal{M}}_{0,n}]$). -/
theorem pixtonDrCycle_zero_codim {g n : ℕ} (hstab : 2 < 2 * g + n)
    {A : Fin n → ℤ} (hA : IsBalancedRamification A) :
    pixtonDrCycle g n 0 A = stratumBasis (DecoratedStratum.mk (trivialPrestableGraph g n)) := by
  classical
  let s₀ := DecoratedStratum.mk (trivialPrestableGraph g n)
  have hmod : ∀ r : ℕ, 1 ≤ r → pixtonModCycle g n 0 r A = stratumBasis s₀ := by
    intro r hr
    rw [pixtonModCycle, ite_eq_left ⟨hstab, hr⟩]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      mul_one, Nat.sub_zero]
    have hnv1 : ∀ nv ∈ Finset.Icc 1 (2 * g + n), nv ≠ 1 →
        labeledStableFinGraphs nv 0 g n = ∅ := by
      intro nv _ hne1
      rw [Finset.eq_empty_iff_forall_notMem]
      intro G _
      have hpos := G.vertexPos
      have hcard := G.toDualGraph.firstBetti_add_card_vertex
      change G.toDualGraph.firstBetti + Fintype.card (Fin nv) = Fintype.card (Fin 0) + 1 at hcard
      simp only [Fintype.card_fin, zero_add] at hcard
      omega
    rw [Finset.sum_eq_single 1]
    · have hG1 : labeledStableFinGraphs 1 0 g n = {(trivialPrestableGraph g n).graph} := by
        ext G
        simp only [labeledStableFinGraphs, Nat.zero_lt_one, ↓reduceDIte, Finset.mem_filter,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, hmem⟩, hgen, _⟩
          by_cases hc : isConnectedRaw t.1
          · rw [dite_eq_left hc, Finset.mem_singleton] at hmem
            subst hmem
            have hg0 : (t.2.1 0).1 = g := by
              simpa [arithmeticGenus_def, firstBetti_def] using hgen
            refine FinDualGraph.ext ?_ ?_ ?_
            · funext e i; exact Fin.elim0 e
            · funext v; fin_cases v; exact hg0
            · funext a; exact Subsingleton.elim _ _
          · rw [dite_eq_right hc] at hmem
            exact False.elim (Finset.notMem_empty _ hmem)
        · rintro rfl
          have hc : isConnectedRaw (trivialPrestableGraph g n).graph.endpoint :=
            (trivialPrestableGraph g n).graph.connected
          refine ⟨⟨((trivialPrestableGraph g n).graph.endpoint, fun _ ↦ ⟨g, Nat.lt_succ_self g⟩,
              (trivialPrestableGraph g n).graph.marking), ?_⟩,
            (trivialPrestableGraph g n).arithmeticGenus_eq,
            isStable_trivialPrestableGraph_iff.mpr hstab⟩
          rw [dite_eq_left hc, Finset.mem_singleton]
      have hdec0 : purePsiDecorations 1 0 n 0 = {0} := by
        ext dec
        simp only [purePsiDecorations, Finset.piAntidiag_zero, Finset.image_singleton,
          Finset.mem_singleton]
        constructor
        · rintro rfl
          exact MonomialDecoration.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
            (funext fun _ ↦ rfl)
        · rintro rfl
          exact MonomialDecoration.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
            (funext fun _ ↦ rfl)
      rw [hG1, Finset.sum_singleton, dite_eq_left (trivialPrestableGraph g n).arithmeticGenus_eq,
        admissibleModWeightings_trivialPrestableGraph hA, Finset.sum_singleton, hdec0,
        Finset.sum_singleton, pixtonDecorationWeight_zero_no_edges]
      have hb0 : (trivialPrestableGraph g n).graph.toDualGraph.firstBetti = 0 := by
        simp [firstBetti_def]
      rw [hb0]
      simp [s₀]
    · intro nv hnv hne1
      rw [hnv1 nv hnv hne1, Finset.sum_empty, smul_zero]
    · intro hnot
      exfalso; exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  ext s
  have hval := pixtonDrCycle_apply_eq_eval_zero (d := 0) hstab (A := A) (s := s)
    (q := Polynomial.C ((stratumBasis s₀) s)) (by simp) (fun r hr ↦ by
      rw [Polynomial.eval_C, hmod r (by omega)])
  simpa using hval

end PixtonCycleConstruction

/-! ### 3. Pure-$\psi$ Tautological Pairing `strataPsiPairing`, Hain, and Genus-$1$ Witness -/

section TautologicalPairingAndWitnesses

private def vertexPsiMultiset {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (b : Fin n → ℕ) (v : Fin Γ.nv) : Multiset ℕ :=
  ((Finset.univ.filter fun h : Fin Γ.ne × Fin 2 ↦ Γ.graph.endpoint h.1 h.2 = v).val.map
      Γ.decoration.psiHalfEdge) +
    ((Finset.univ.filter fun a : Fin n ↦ Γ.graph.marking a = v).val.map
      fun a ↦ Γ.decoration.psiLeg a + b a)

private def stratumPsiTopEval {g n : ℕ} (b : Fin n → ℕ) (Γ : DecoratedPrestableGraph g n) : ℚ :=
  if Γ.decoration.kappa = 0 then
    ∏ v : Fin Γ.nv, wittenKontsevichPsi (Γ.graph.genus v) (vertexPsiMultiset Γ b v)
  else 0

private theorem stratumPsiTopEval_iso {g n : ℕ} (b : Fin n → ℕ)
    {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) :
    stratumPsiTopEval b Γ₁ = stratumPsiTopEval b Γ₂ := by
  unfold stratumPsiTopEval
  have hk_iff : Γ₁.decoration.kappa = 0 ↔ Γ₂.decoration.kappa = 0 := by
    constructor <;> intro hk <;> ext v
    · obtain ⟨u, rfl⟩ := f.toHalfEdgeIso.vertexEquiv.surjective v
      rw [f.kappa_vertexEquiv, hk]; rfl
    · rw [← f.kappa_vertexEquiv, hk]; rfl
  by_cases hk : Γ₁.decoration.kappa = 0
  · rw [ite_eq_left hk, ite_eq_left (hk_iff.mp hk)]
    rw [← f.toHalfEdgeIso.vertexEquiv.prod_comp]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hgv : Γ₁.graph.genus v = Γ₂.graph.genus (f.toHalfEdgeIso.vertexEquiv v) :=
      (f.toHalfEdgeIso.genus_vertexEquiv v).symm
    rw [hgv]
    congr 1
    unfold vertexPsiMultiset
    congr 1
    · let he : Fin Γ₁.ne × Fin 2 ≃ Fin Γ₂.ne × Fin 2 := f.toHalfEdgeIso.halfEdgeEquiv
      have hflt : (Finset.univ.filter fun h : Fin Γ₂.ne × Fin 2 ↦
          Γ₂.graph.endpoint h.1 h.2 = f.toHalfEdgeIso.vertexEquiv v) =
          (Finset.univ.filter fun h : Fin Γ₁.ne × Fin 2 ↦
            Γ₁.graph.endpoint h.1 h.2 = v).map he.toEmbedding := by
        ext h₂
        obtain ⟨⟨e₁, i₁⟩, rfl⟩ := he.surjective h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
          Equiv.symm_apply_apply]
        change Γ₂.graph.toDualGraph.endpoint (f.toHalfEdgeIso.edgeEquiv e₁)
            (f.toHalfEdgeIso.branchPerm e₁ i₁) = f.toHalfEdgeIso.vertexEquiv v ↔ _
        rw [f.toHalfEdgeIso.endpoint_edgeEquiv]
        exact f.toHalfEdgeIso.vertexEquiv.injective.eq_iff
      rw [hflt, Finset.map_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun ⟨e, i⟩ _ ↦ (f.psiHalfEdge_edgeEquiv e i).symm
    · have hflt : (Finset.univ.filter fun a : Fin n ↦
          Γ₂.graph.marking a = f.toHalfEdgeIso.vertexEquiv v) =
          Finset.univ.filter fun a : Fin n ↦ Γ₁.graph.marking a = v := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmk : Γ₂.graph.marking a = f.toHalfEdgeIso.vertexEquiv (Γ₁.graph.marking a) :=
          (f.toHalfEdgeIso.vertexEquiv_marking a).symm
        rw [hmk]
        exact f.toHalfEdgeIso.vertexEquiv.injective.eq_iff
      rw [hflt]
      refine Multiset.map_congr rfl fun a _ ↦ by rw [f.psiLeg_eq]
  · rw [ite_eq_right hk, ite_eq_right (hk ∘ hk_iff.mpr)]

/-- **Pure-$\psi$ tautological intersection pairing**
$\langle -, \psi_1^{b_1} \cdots \psi_n^{b_n} \rangle_{\overline{\mathcal{M}}_{g,n}} :
\mathrm{StrataSpace}\;g\;n \to_{\mathbb{Q}} \mathbb{Q}$, evaluating any linear combination of
pure-$\psi$ strata against $\prod_{i=1}^n \psi_i^{b_i}$ via vertexwise Witten--Kontsevich
descendant correlators. -/
noncomputable def strataPsiPairing {g n : ℕ} (b : Fin n → ℕ) : StrataSpace g n →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun s : DecoratedStratum g n ↦
    LinearMap.toSpanSingleton ℚ ℚ
      (Quotient.lift (s := DecoratedPrestableGraph.instSetoid g n) (stratumPsiTopEval b)
        (fun _ _ ⟨f⟩ ↦ stratumPsiTopEval_iso b f) s)

private theorem strataPsiPairing_stratumBasis_mk {g n : ℕ} (b : Fin n → ℕ)
    (Γ : DecoratedPrestableGraph g n) :
    strataPsiPairing b (stratumBasis (DecoratedStratum.mk Γ)) =
      if Γ.decoration.kappa = 0 then
        ∏ v : Fin Γ.nv, wittenKontsevichPsi (Γ.graph.genus v) (vertexPsiMultiset Γ b v)
      else 0 := by
  rw [strataPsiPairing, stratumBasis_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    one_smul]
  rfl

/-- **Polynomiality on trees, genus-$0$ triviality, and Hain's compact-type formula** (proved under
standard Lean axioms):
1. $\mathsf{P}_0^0(A) = [\overline{\mathcal{M}}_{0,n}]$ for every $n \ge 3$ and balanced $A$;
2. For every separating divisor $D(I_1 \mid I_1^c)$ and $r > \mathrm{ramificationNorm}\;A$, the
   $\bmod\,r$ edge weight sum agrees with the polynomial $|a_{I_1}| r - a_{I_1}^2 \in \mathbb{Q}[r]$
   evaluating at $r = 0$ to $-a_{I_1}^2$ (so $2^{-1} (-a_{I_1}^2) = -\frac{1}{2} a_{I_1}^2$, Hain's
   compact-type divisor coefficient). -/
theorem pixton_dr_polynomiality_hain {n : ℕ} (hn : 3 ≤ n) (I₁ : Finset (Fin n))
    {A : Fin n → ℤ} (hA : IsBalancedRamification A) {r : ℕ} (hr : ramificationNorm A < r) :
    pixtonDrCycle 0 n 0 A = stratumBasis (DecoratedStratum.mk (trivialPrestableGraph 0 n)) ∧
      (∑ w ∈ admissibleModWeightings (twoVertexTreeGraph n I₁).graph r A,
          ((w (0, 0) : ℕ) : ℚ) * ((w (0, 1) : ℕ) : ℚ)) =
        (((∑ i ∈ I₁, A i).natAbs : ℕ) : ℚ) * (r : ℚ) - ((∑ i ∈ I₁, A i : ℤ) : ℚ) ^ 2 := by
  refine ⟨pixtonDrCycle_zero_codim (by omega) hA, ?_⟩
  have hh := (hain_separating_edge_weight_poly I₁ hA hr).1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hh
  exact hh

/-- Smooth genus-$g$, $n$-marked prestable graph decorated by $\psi_i$ at leg `i`. -/
abbrev smoothPsiLegGraph (g n : ℕ) (i : Fin n) : DecoratedPrestableGraph g n where
  nv := 1
  ne := 0
  graph := (trivialPrestableGraph g n).graph
  arithmeticGenus_eq := (trivialPrestableGraph g n).arithmeticGenus_eq
  decoration :=
    { kappa := 0
      psiHalfEdge := fun h ↦ Fin.elim0 h.1
      psiLeg := fun a ↦ if a = i then 1 else 0 }

/-- **Non-degenerate genus-$1$ two-point witness (`dr1_two_point_witness`)** proved under standard
Lean axioms:
1. For every $r \ge 1$ and $a \in \mathbb{Z}$, the self-loop contribution
   $\frac{1}{2r} \sum_{w \in W_{\Gamma_{\mathrm{loop}}, r}(a,-a)} w(0,0) w(0,1)$ equals the
   quadratic polynomial $\frac{r^2 - 1}{12} \in \mathbb{Q}[r]$, whose $r = 0$ constant term times
   $2^{-1}$ equals $-\frac{1}{24}$;
2. Forming the genus-$1$ cycle representative
   $\mathrm{dr1Elem}(a) := \frac{a^2}{2}[\Gamma_{\mathrm{sm}}, \psi_0] +
   \frac{a^2}{2}[\Gamma_{\mathrm{sm}}, \psi_1] - \frac{1}{24}[\Gamma_{\mathrm{loop}}] \in
   \mathrm{StrataSpace}\;1\;2$, its $\psi_0$-intersection number on $\overline{\mathcal{M}}_{1,2}$
   equals $\frac{a^2 - 1}{24}$ (in particular $-\frac{1}{24} = -\int_{\overline{\mathcal{M}}_{1,1}}
   \lambda_1$ at $a = 0$). -/
theorem dr1_two_point_witness (a : ℤ) :
    let dr1Elem : StrataSpace 1 2 :=
      (((a : ℚ) ^ 2 / 2) • stratumBasis (DecoratedStratum.mk (smoothPsiLegGraph 1 2 0))) +
        (((a : ℚ) ^ 2 / 2) • stratumBasis (DecoratedStratum.mk (smoothPsiLegGraph 1 2 1))) -
        ((1 / 24 : ℚ) • stratumBasis (DecoratedStratum.mk (selfLoopPrestableGraph 0 2)))
    (∀ r : ℕ, 1 ≤ r →
        ((2 * (r : ℚ))⁻¹) *
            (∑ w ∈ admissibleModWeightings (selfLoopFinGraph 0 2) r ![a, -a],
              ((w (0, 0) : ℕ) : ℚ) * ((w (0, 1) : ℕ) : ℚ)) =
          ((r : ℚ) ^ 2 - 1) / 12) ∧
      strataPsiPairing ![1, 0] dr1Elem = ((a : ℚ) ^ 2 - 1) / 24 ∧
      dr1Elem ≠ 0 := by
  intro dr1Elem
  refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · rw [sum_selfLoop_weight_prod hr (isBalancedRamification_twoPoint a)]
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hr0]
    ring
  · simp only [dr1Elem, map_sub, map_add, map_smul, strataPsiPairing_stratumBasis_mk, smul_eq_mul]
    have hsm0 : (∏ v : Fin 1, wittenKontsevichPsi
        ((smoothPsiLegGraph 1 2 0).graph.genus v)
        (vertexPsiMultiset (smoothPsiLegGraph 1 2 0) ![1, 0] v)) = 1 / 24 := by
      rw [Fin.prod_univ_one]
      have hm : vertexPsiMultiset (smoothPsiLegGraph 1 2 0) ![1, 0] 0 = {2, 0} := rfl
      rw [hm, Multiset.pair_comm 2 0]
      exact wittenKontsevichPsi_one_zero_two
    have hsm1 : (∏ v : Fin 1, wittenKontsevichPsi
        ((smoothPsiLegGraph 1 2 1).graph.genus v)
        (vertexPsiMultiset (smoothPsiLegGraph 1 2 1) ![1, 0] v)) = 1 / 24 := by
      rw [Fin.prod_univ_one]
      have hm : vertexPsiMultiset (smoothPsiLegGraph 1 2 1) ![1, 0] 0 = {1, 1} := rfl
      rw [hm]
      exact wittenKontsevichPsi_one_one_one
    have hloop : (∏ v : Fin 1, wittenKontsevichPsi
        ((selfLoopPrestableGraph 0 2).graph.genus v)
        (vertexPsiMultiset (selfLoopPrestableGraph 0 2) ![1, 0] v)) = 1 := by
      rw [Fin.prod_univ_one]
      have hm : vertexPsiMultiset (selfLoopPrestableGraph 0 2) ![1, 0] 0 =
          1 ::ₘ ({0, 0, 0} : Multiset ℕ) := by decide
      have hgen : (selfLoopPrestableGraph 0 2).graph.genus 0 = 0 := rfl
      rw [hm, hgen, wittenKontsevichPsi_cons_one (by decide),
        show ({0, 0, 0} : Multiset ℕ) = 0 ::ₘ 0 ::ₘ {0} from rfl, wittenKontsevichPsi_zero_three]
      norm_num
    have hkl : (0 : MonomialDecoration 1 1 2).kappa = 0 := rfl
    simp only [↓reduceIte, hkl, hsm0, hsm1, hloop]
    ring
  · intro hzero
    let sLoop : DecoratedStratum 1 2 := DecoratedStratum.mk (selfLoopPrestableGraph 0 2)
    have hs0 : DecoratedStratum.mk (smoothPsiLegGraph 1 2 0) ≠ sLoop := by
      intro h
      have he := congrArg DecoratedStratum.edgeCount h
      simp [sLoop, smoothPsiLegGraph, selfLoopPrestableGraph] at he
    have hs1 : DecoratedStratum.mk (smoothPsiLegGraph 1 2 1) ≠ sLoop := by
      intro h
      have he := congrArg DecoratedStratum.edgeCount h
      simp [sLoop, smoothPsiLegGraph, selfLoopPrestableGraph] at he
    have happ := congrFun (congrArg DFunLike.coe hzero) sLoop
    simp only [dr1Elem, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, stratumBasis_def,
      Finsupp.single_eq_of_ne (Ne.symm hs0), Finsupp.single_eq_of_ne (Ne.symm hs1),
      sLoop, Finsupp.single_eq_same] at happ
    norm_num at happ

/-- **Sharpness of the balance hypothesis `IsBalancedRamification A`**: when `∑ i, A i ≠ 0`
(specifically `A = ![1, 0, 0]` on $\overline{\mathcal{M}}_{0,3}$), for every `r ≥ 2` there are
zero admissible $\bmod\,r$ weightings, so `pixtonDrCycle 0 3 0 ![1, 0, 0] = 0 ≠
stratumBasis (.mk (trivialPrestableGraph 0 3))`. -/
theorem pixton_balance_hypothesis_sharp :
    ¬IsBalancedRamification (![1, 0, 0] : Fin 3 → ℤ) ∧
      pixtonDrCycle 0 3 0 ![1, 0, 0] = 0 ∧
      pixtonDrCycle 0 3 0 ![1, 0, 0] ≠
        stratumBasis (DecoratedStratum.mk (trivialPrestableGraph 0 3)) := by
  have h0 : pixtonDrCycle 0 3 0 ![1, 0, 0] = 0 := by
    have hmod0 : ∀ r : ℕ, 2 ≤ r → pixtonModCycle 0 3 0 r ![1, 0, 0] = 0 := by
      intro r hr
      unfold pixtonModCycle
      rw [ite_eq_left ⟨by decide, by omega⟩]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.range_one, Finset.sum_singleton]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun G _ ↦ ?_)
      split_ifs with hg
      · refine smul_eq_zero_of_right _ ?_
        have hemp : admissibleModWeightings G r ![1, 0, 0] = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hmod := sum_mod_eq_zero_of_isAdmissibleModWeighting
            (mem_admissibleModWeightings_iff.mp hw)
          have hsum : (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℤ) i) = 1 := by decide
          rw [hsum, Int.emod_eq_of_lt (by omega) (by omega)] at hmod
          omega
        rw [hemp, Finset.sum_empty]
      · rfl
    ext s
    have hram : ramificationNorm (![1, 0, 0] : Fin 3 → ℤ) = 1 := by decide
    have hval := pixtonDrCycle_apply_eq_eval_zero (g := 0) (n := 3) (d := 0) (by decide)
      (A := ![1, 0, 0]) (s := s) (q := 0) (by simp) (fun r hr ↦ by
        rw [hram] at hr
        simp [hmod0 r (by omega)])
    simpa using hval
  refine ⟨by rw [isBalancedRamification_iff]; decide, h0, ?_⟩
  rw [h0]
  exact fun heq ↦ stratumBasis_ne_zero _ heq.symm

end TautologicalPairingAndWitnesses

/-! ### 4. Published Literature Pillars: Zagier--Pixton, JPPZ, and Clader--Janda -/

section JppzPillars

/-- **Zagier--Pixton Stratum Polynomiality Theorem**
(F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, *Double ramification cycles on the moduli
spaces of curves*, Publ. Math. Inst. Hautes Études Sci. **125** (2017), 221--266, Appendix A,
Proposition A1): for every stable `(g, n)` (`2 < 2 * g + n`), codimension `d`, balanced
ramification vector `A : Fin n → ℤ`, stratum `s : DecoratedStratum g n`, and modulus
`r > ramificationNorm A`, `pixtonModCycle g n d r A s` agrees with the polynomial
`(pixtonInterpPoly g n d A s).eval (r : ℚ)`. -/
megatheorem zagier_pixton_stratum_polynomiality (g n d : ℕ) (hstab : 2 < 2 * g + n)
    (A : Fin n → ℤ) (hA : IsBalancedRamification A) (s : DecoratedStratum g n)
    (r : ℕ) (hr : ramificationNorm A < r) :
    (pixtonInterpPoly g n d A s).eval (r : ℚ) = pixtonModCycle g n d r A s

/-- **Pixton--JPPZ--Clader--Janda Tautological Vanishing in Codimension $> g$**
(F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, Publ. Math. Inst. Hautes Études Sci.
**125** (2017), 221--266, Theorem 2; E. Clader and F. Janda, *Pixton's double ramification cycle
relations*, Geom. Topol. **22** (2018), 1069--1108, Theorem 1.1): for every stable `(g, n)`
(`2 < 2 * g + n`), codimension `d > g`, balanced ramification profile `A : Fin n → ℤ`, and leg
$\psi$-monomial `b : Fin n → ℕ`, the tautological pairing of $\mathsf{P}_g^d(A)$ against
$\prod_i \psi_i^{b_i}$ vanishes. -/
megatheorem clader_janda_pixton_vanishing (g n d : ℕ) (hstab : 2 < 2 * g + n) (hd : g < d)
    (A : Fin n → ℤ) (hA : IsBalancedRamification A) (b : Fin n → ℕ) :
    strataPsiPairing b (pixtonDrCycle g n d A) = 0

/-- **Janda--Pandharipande--Pixton--Zvonkine Zero-Ramification $\lambda_g$ Intersection Formula**
(F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, Publ. Math. Inst. Hautes Études Sci.
**125** (2017), 221--266, Theorem 1; C. Faber and R. Pandharipande, Ann. of Math. (2) **157**
(2003), 97--124, Theorem 1): at zero ramification `A = 0`, $\mathsf{DR}_g(0) = (-1)^g \lambda_g$
in $R^g(\overline{\mathcal{M}}_{g,n})$, so pairing `doubleRamificationCycle g n 0` against any
$\psi$-monomial `b` with `(∑ i, b i) + 3 = 2 * g + n` evaluates to
$(-1)^g \binom{2g - 3 + n}{b_1, \dots, b_n}
\frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!}$. -/
megatheorem jppz_zero_ramification_lambda_g_pairing (g n : ℕ) (hstab : 2 < 2 * g + n)
    (b : Fin n → ℕ) (hb : (∑ i : Fin n, b i) + 3 = 2 * g + n) :
    strataPsiPairing b (doubleRamificationCycle g n 0) =
      ((-1 : ℚ) ^ g) * (Nat.multinomial Finset.univ b : ℚ) *
        (if g = 0 then 1
         else (((2 : ℚ) ^ (2 * g - 1) - 1) / (2 : ℚ) ^ (2 * g - 1)) *
           (|bernoulli' (2 * g)| / (((2 * g)! : ℕ) : ℚ)))

/-- Combined **Janda--Pandharipande--Pixton--Zvonkine Formula and Pixton Vanishing Theorem**
(Janda, Pandharipande, Pixton, and Zvonkine, Publ. Math. Inst. Hautes Études Sci. **125** (2017),
221--266, Theorems 1 & 2; Clader and Janda, Geom. Topol. **22** (2018), Theorem 1.1). -/
@[megatheorem_corollary]
theorem jppz_double_ramification_formula (g n d : ℕ) (hstab : 2 < 2 * g + n) (hd : g < d)
    (A : Fin n → ℤ) (hA : IsBalancedRamification A) (s : DecoratedStratum g n)
    (r : ℕ) (hr : ramificationNorm A < r)
    (bVan : Fin n → ℕ) (bTop : Fin n → ℕ) (hbTop : (∑ i : Fin n, bTop i) + 3 = 2 * g + n) :
    (pixtonInterpPoly g n d A s).eval (r : ℚ) = pixtonModCycle g n d r A s ∧
      strataPsiPairing bVan (pixtonDrCycle g n d A) = 0 ∧
      strataPsiPairing bTop (doubleRamificationCycle g n 0) =
        ((-1 : ℚ) ^ g) * (Nat.multinomial Finset.univ bTop : ℚ) *
          (if g = 0 then 1
           else (((2 : ℚ) ^ (2 * g - 1) - 1) / (2 : ℚ) ^ (2 * g - 1)) *
             (|bernoulli' (2 * g)| / (((2 * g)! : ℕ) : ℚ))) :=
  ⟨zagier_pixton_stratum_polynomiality g n d hstab A hA s r hr,
    clader_janda_pixton_vanishing g n d hstab hd A hA bVan,
    jppz_zero_ramification_lambda_g_pairing g n hstab bTop hbTop⟩

end JppzPillars

end AlgebraicGeometry
