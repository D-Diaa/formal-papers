module

public import PaperLib.GroupTheory.SingerCycle.Linear
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.GroupTheory.Index

/-!
# Small-Base Intersections for Linear Singer Normalizers

Pure-proof under standard Lean axioms that for any finite field extension $L / F$ of degree $n =
[L : F]$, the Frobenius
normalizer $H = \mathrm{Sin}(L/F) \rtimes \langle \varphi \rangle \le \mathrm{GL}_F(L)$ admits a
single conjugate with $H \cap H^g = Z(\mathrm{GL}_F(L))$ for $n \ge 5$, two conjugates with
$H \cap H^{g_1} \cap H^{g_2} = Z(\mathrm{GL}_F(L))$ for $n = 3, 4$, and two conjugates with
$H \cap H^{g_1} \cap H^{g_2} \le \mathrm{Core}_{\mathrm{GL}_F(L)}(H)$ for every $n \ge 1$.

## Main declarations

- `SingerCycle.exists_trace_eq_zero_and_forall_frob_ne`, `SingerCycle.traceTransvection`,
  `SingerCycle.mem_scalar_of_commute_traceTransvection`
- `SingerCycle.exists_conj_inf_linearSingerNormalizer_eq_center_of_five_le`,
  `SingerCycle.exists_two_conj_inf_linearSingerNormalizer_eq_center_of_eq_four`,
  `SingerCycle.exists_two_conj_inf_linearSingerNormalizer_eq_center_of_eq_three`,
  `SingerCycle.exists_two_conj_inf_linearSingerNormalizer_le_normalCore_of_eq_two`
- `SingerCycle.exists_two_conj_inf_linearSingerNormalizer_le_normalCore`,
  `SingerCycle.exists_conj_inf_linearSingerNormalizerMatrix_eq_center_of_five_le`,
  `SingerCycle.exists_two_conj_inf_linearSingerNormalizerMatrix_le_normalCore`
-/

@[expose] public section

namespace SingerCycle

section TraceUtilities

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

private lemma card_ge_two : 2 ≤ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

omit [Finite F] in
private lemma finite_linearEquiv : Finite (L ≃ₗ[F] L) :=
  Finite.of_injective (fun g : L ≃ₗ[F] L ↦ (g : L → L)) DFunLike.coe_injective

private noncomputable def frobRingHom (r : ℕ) : L →+* L :=
  let _ : Fintype F := Fintype.ofFinite F
  (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ r).toRingHom

private lemma frobRingHom_apply (r : ℕ) (x : L) :
    frobRingHom (F := F) r x = x ^ (Nat.card F ^ r) := by
  let _ : Fintype F := Fintype.ofFinite F
  change (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ r) x = _
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card]

private lemma frobRingHom_one_apply (x : L) : frobRingHom (F := F) 1 x = x ^ Nat.card F := by
  rw [frobRingHom_apply, pow_one]

private lemma pow_card_pow_finrank (x : L) : x ^ (Nat.card F ^ Module.finrank F L) = x := by
  simpa using DFunLike.congr_fun (frobeniusLinearEquiv_pow_finrank F L) x

private lemma pow_card_pow_mod_finrank (k : ℕ) (x : L) :
    x ^ (Nat.card F ^ (k % Module.finrank F L)) = x ^ (Nat.card F ^ k) := by
  simpa using DFunLike.congr_fun (by rw [← orderOf_frobeniusLinearEquiv F L, pow_mod_orderOf] :
    frobeniusLinearEquiv F L ^ (k % Module.finrank F L) = frobeniusLinearEquiv F L ^ k) x

private lemma frobRingHom_pow_card_pow (r s : ℕ) (x : L) :
    frobRingHom (F := F) s (x ^ (Nat.card F ^ r)) =
      x ^ (Nat.card F ^ ((r + s) % Module.finrank F L)) := by
  rw [frobRingHom_apply, ← pow_mul, ← pow_add, pow_card_pow_mod_finrank]

private lemma mod_sub_add_cancel {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (n + (a + b) % n - b) % n = a := by
  rcases lt_or_ge (a + b) n with h | h
  · rw [Nat.mod_eq_of_lt h, show n + (a + b) - b = n + a by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · rw [show (a + b) % n = a + b - n by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)],
      show n + (a + b - n) - b = a by omega, Nat.mod_eq_of_lt ha]

private lemma frob_linear_combination_eq_zero {c : Fin (Module.finrank F L) → L}
    (hc : ∀ v : L, ∑ i : Fin (Module.finrank F L), c i * v ^ (Nat.card F ^ i.1) = 0) :
    ∀ i, c i = 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have hq : 2 ≤ Nat.card F := card_ge_two; have hn : 0 < Module.finrank F L := Module.finrank_pos
  let P : Polynomial L :=
    ∑ i : Fin (Module.finrank F L), Polynomial.C (c i) * Polynomial.X ^ (Nat.card F ^ i.1)
  have hP_deg : P.natDegree ≤ Nat.card F ^ (Module.finrank F L - 1) :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hP_zero : P = 0 := by_contra fun hP_ne ↦ by
    have hcard : Nat.card F ^ Module.finrank F L ≤ P.natDegree := calc
      Nat.card F ^ Module.finrank F L = Fintype.card L := by
        rw [Module.card_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card fun v _ ↦ by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          change Polynomial.evalRingHom v P = 0
          simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Polynomial.eval_X]
          exact hc v
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    have := Nat.pow_lt_pow_right (a := Nat.card F) (by omega)
      (by omega : Module.finrank F L - 1 < Module.finrank F L); omega
  intro k; have hcoeff := congrArg (Polynomial.lcoeff L (Nat.card F ^ k.1)) hP_zero
  simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, map_zero] at hcoeff
  rw [Finset.sum_eq_single k (fun i _ hik ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ Nat.card F) heq.symm)) hik)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)] at hcoeff; simpa using hcoeff

private lemma frob2_eq_zero (hn : Module.finrank F L = 2) {c₀ c₁ : L}
    (h : ∀ v : L, c₀ * v + c₁ * v ^ Nat.card F = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have hc0 := frob_linear_combination_eq_zero (c := fun i : Fin (Module.finrank F L) ↦
    if i.1 = 0 then c₀ else c₁) fun v ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ (if t = 0 then c₀ else c₁) * v ^ (Nat.card F ^ t)),
        hn, Finset.sum_range_succ, Finset.sum_range_one]; simpa using h v
  exact ⟨by simpa using hc0 ⟨0, by omega⟩, by simpa using hc0 ⟨1, by omega⟩⟩

private lemma sum_pow_lt_pow_succ {q : ℕ} (hq : 2 ≤ q) :
    ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, q ^ d < q ^ (m + 1)
  | 0 => by simp; omega
  | m + 1 => by
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have := sum_pow_lt_pow_succ hq m
    exact (by omega : q ^ (m + 1) + ∑ d ∈ Finset.Icc 1 m, q ^ d < 2 * q ^ (m + 1)).trans_le
      ((Nat.mul_le_mul_right _ hq).trans_eq (pow_succ' q _).symm)

omit [Finite L] [Algebra F L] in
private lemma card_fixed_pow_le [Fintype L] [DecidableEq L] {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun x : L ↦ x ^ (Nat.card F ^ k) = x).card ≤ Nat.card F ^ k := by
  have hqk : 2 ≤ Nat.card F ^ k := le_trans (card_ge_two (F := F)) (Nat.le_self_pow (by omega) _)
  let P : Polynomial L := Polynomial.X ^ (Nat.card F ^ k) - Polynomial.X
  have hP_ne : P ≠ 0 := fun h ↦ one_ne_zero (α := L) <| by
    simpa [P, Polynomial.coeff_X, show ¬(1 = Nat.card F ^ k) by omega] using
      congrArg (fun p : Polynomial L ↦ p.coeff (Nat.card F ^ k)) h
  refine (Finset.card_le_card (t := P.roots.toFinset) fun x hx ↦ ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_X_le.trans (by omega))))))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  simp [P, (Finset.mem_filter.mp hx).2]

omit [Finite L] in
private lemma card_filter_trace_eq_zero [Fintype L]
    [DecidablePred fun x : L ↦ Algebra.trace F L x = 0] :
    (Finset.univ.filter fun x : L ↦ Algebra.trace F L x = 0).card =
      Nat.card F ^ (Module.finrank F L - 1) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨y, hy⟩ : ∃ y : L, Algebra.trace F L y ≠ 0 := by_contra fun h ↦ by
    push Not at h
    exact one_ne_zero ((traceForm_nondegenerate F L).1 1 fun y ↦ by simpa using h y)
  have hadd := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F L)
  rw [show LinearMap.range (Algebra.trace F L) = ⊤ from
    eq_top_iff.mpr fun c _ ↦ ⟨(c * (Algebra.trace F L y)⁻¹) • y, by simp [hy]⟩,
    finrank_top, Module.finrank_self] at hadd
  have : Fintype (LinearMap.ker (Algebra.trace F L)) := Fintype.ofFinite _
  simpa [Fintype.card_subtype] using (by
    rw [Module.card_eq_pow_finrank (K := F),
      show Module.finrank F (LinearMap.ker (Algebra.trace F L)) = Module.finrank F L - 1 by omega,
      Nat.card_eq_fintype_card] :
    Fintype.card (LinearMap.ker (Algebra.trace F L)) = Nat.card F ^ (Module.finrank F L - 1))

private lemma trace_pow_card_pow (k : ℕ) (x : L) :
    Algebra.trace F L (x ^ (Nat.card F ^ k)) = Algebra.trace F L x := by
  have hstep (y : L) : Algebra.trace F L (y ^ Nat.card F) = Algebra.trace F L y := by
    apply FaithfulSMul.algebraMap_injective F L
    rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
      Finset.sum_congr rfl fun i _ ↦ (by rw [← pow_mul, ← pow_succ'] :
        (y ^ Nat.card F) ^ (Nat.card F ^ i) = y ^ (Nat.card F ^ (i + 1)))]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Module.finrank_pos (R := F) (M := L)))
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ', ← Nat.succ_eq_add_one, ← hm,
      pow_card_pow_finrank, pow_zero, pow_one, add_comm]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, hstep, ih]

private lemma pow_card_eq_self_iff_mem_range_algebraMap (x : L) :
    x ^ Nat.card F = x ↔ x ∈ Set.range (algebraMap F L) := by
  constructor
  · intro hx; let _ : Fintype F := Fintype.ofFinite F
    let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
    let K := IntermediateField.fixedField (Subgroup.zpowers φ)
    have hK_top : Module.finrank K L = Module.finrank F L := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
        FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    have hK_one : Module.finrank F K = 1 :=
      Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := F) (M := L))
        (by simpa [hK_top] using Module.finrank_mul_finrank F K L)
    have hxK : x ∈ K := fun ⟨_, k, hk⟩ ↦ hk ▸ Subgroup.zpowers_le.mpr
      (show φ ∈ MulAction.stabilizer Gal(L/F) x by
        change φ x = x; rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
          ← Nat.card_eq_fintype_card]; exact hx) ⟨k, rfl⟩
    rwa [IntermediateField.finrank_eq_one_iff.mp hK_one, IntermediateField.mem_bot] at hxK
  · rintro ⟨c, rfl⟩; have : Fintype F := Fintype.ofFinite F
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma mem_scalar_of_pow_card_eq_self {h : L ≃ₗ[F] L} {a : Lˣ}
    (hh : ∀ v : L, h v = (a : L) * v) (ha : (a : L) ^ Nat.card F = (a : L)) :
    h ∈ scalarLinearEquivSubgroup F L := by
  obtain ⟨c, hc⟩ := (pow_card_eq_self_iff_mem_range_algebraMap (F := F) (a : L)).mp ha
  exact ⟨Units.mk0 c fun h0 ↦ a.ne_zero (by rw [← hc, h0, map_zero]),
    by ext v; simp [hh v, Algebra.smul_def, hc]⟩

private lemma center_le_map_conj_linearSingerNormalizer (g : L ≃ₗ[F] L) :
    Subgroup.center (L ≃ₗ[F] L) ≤
      (linearSingerNormalizer F L).map (MulAut.conj g).toMonoidHom := fun z hz ↦
  ⟨z, scalarLinearEquivSubgroup_le_linearSingerNormalizer F L
      ((scalarLinearEquivSubgroup_eq_center F L).symm ▸ hz),
    by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
       rw [Subgroup.mem_center_iff.mp hz g]; group⟩

/-- For every finite field extension $L / F$ of degree $[L : F] \ge 3$, there exists an element
$\beta \in L$ with $\mathrm{Tr}_{L/F}(\beta) = 0$ that is not fixed by any nontrivial power
$\varphi^j$ ($0 < j < [L : F]$) of the $F$-Frobenius automorphism. -/
theorem exists_trace_eq_zero_and_forall_frob_ne (hn : 3 ≤ Module.finrank F L) :
    ∃ β : L, Algebra.trace F L β = 0 ∧
      ∀ j : ℕ, 0 < j → j < Module.finrank F L → β ^ (Nat.card F ^ j) ≠ β := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have hq : 2 ≤ Nat.card F := card_ge_two; set n := Module.finrank F L
  let K₀ : Finset L := Finset.univ.filter fun x : L ↦ Algebra.trace F L x = 0
  let B : Finset L := (Finset.Icc 1 (n / 2)).biUnion fun d ↦
    Finset.univ.filter fun x : L ↦ x ^ (Nat.card F ^ d) = x
  have hB_lt : B.card < K₀.card :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd ↦
      card_fixed_pow_le (Finset.mem_Icc.mp hd).1)).trans_lt
      ((sum_pow_lt_pow_succ hq (n / 2)).trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans
        card_filter_trace_eq_zero.symm.le))
  obtain ⟨β, hβK₀, hβB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
  refine ⟨β, (Finset.mem_filter.mp hβK₀).2, fun j hj0 hjn hfix ↦ hβB ?_⟩
  set d := Nat.gcd j n
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left n hj0
  have hd_le : d ≤ n / 2 := by
    have := lt_of_le_of_lt (Nat.gcd_le_left n hj0) hjn
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right j n; have : 2 ≤ m := by nlinarith
    exact (by omega : d = d * 2 / 2) ▸
      (Nat.div_le_div_right (Nat.mul_le_mul_left d this)).trans (by rw [← hm])
  refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ β, ?_⟩⟩
  let φ := frobeniusLinearEquiv F L; let Hβ := MulAction.stabilizer (L ≃ₗ[F] L) β
  have hφj : φ ^ (j : ℤ) ∈ Hβ := by
    change (φ ^ (j : ℤ)) β = β; rw [zpow_natCast, frobeniusLinearEquiv_pow_apply]; exact hfix
  have hφn : φ ^ (n : ℤ) ∈ Hβ := by
    change (φ ^ (n : ℤ)) β = β
    rw [zpow_natCast, frobeniusLinearEquiv_pow_apply, pow_card_pow_finrank]
  simpa [φ, Hβ, MulAction.mem_stabilizer_iff] using (show φ ^ (d : ℤ) ∈ Hβ by
    rw [Nat.gcd_eq_gcd_ab j n, zpow_add, zpow_mul, zpow_mul]
    exact Hβ.mul_mem (Hβ.zpow_mem hφj _) (Hβ.zpow_mem hφn _))

end TraceUtilities

section TraceTransvection

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

/-- The $F$-linear trace transvection $v \mapsto v + \mathrm{Tr}_{L/F}(\beta v) \cdot 1$ associated
with a trace-zero element $\beta \in L$. -/
noncomputable def traceTransvection (β : L) (htr : Algebra.trace F L β = 0) : L ≃ₗ[F] L where
  toFun v := v + Algebra.trace F L (β * v) • (1 : L)
  invFun v := v - Algebra.trace F L (β * v) • (1 : L)
  left_inv v := by
    dsimp only; rw [mul_add, mul_smul_comm, mul_one, map_add, map_smul, htr, smul_zero, add_zero,
      add_sub_cancel_right]
  right_inv v := by
    dsimp only; rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, htr, smul_zero, sub_zero,
      sub_add_cancel]
  map_add' u v := by rw [mul_add, map_add, add_smul]; abel
  map_smul' c v := by rw [RingHom.id_apply, mul_smul_comm, map_smul, smul_add, smul_assoc]

/-- Definitional underlying function of `SingerCycle.traceTransvection`. -/
lemma traceTransvection_def (β : L) (htr : Algebra.trace F L β = 0) :
    (traceTransvection F L β htr : L → L) = fun v ↦ v + Algebra.trace F L (β * v) • (1 : L) := rfl

@[simp, grind =] theorem traceTransvection_apply (β : L) (htr : Algebra.trace F L β = 0) (v : L) :
    traceTransvection F L β htr v = v + Algebra.trace F L (β * v) • (1 : L) := rfl

@[simp, grind =] theorem traceTransvection_symm_apply (β : L) (htr : Algebra.trace F L β = 0)
    (v : L) : (traceTransvection F L β htr).symm v = v - Algebra.trace F L (β * v) • (1 : L) := rfl

variable {F L} [Finite F] [Finite L]

/-- Scalar rigidity: if $h \in \mathrm{Sin}(L/F) \rtimes \langle \varphi \rangle$ commutes with
`SingerCycle.traceTransvection` $F\ L\ \beta\ htr$ for a trace-zero element $\beta$ fixed by no
nontrivial Frobenius power, then $h$ is scalar. -/
theorem mem_scalar_of_commute_traceTransvection {β : L} {htr : Algebra.trace F L β = 0}
    (hβ : ∀ j : ℕ, 0 < j → j < Module.finrank F L → β ^ (Nat.card F ^ j) ≠ β)
    {h : L ≃ₗ[F] L} (hh : h ∈ linearSingerNormalizer F L)
    (hcomm : h * traceTransvection F L β htr = traceTransvection F L β htr * h) :
    h ∈ scalarLinearEquivSubgroup F L := by
  obtain ⟨a, j, hj, hv⟩ := mem_linearSingerNormalizer_iff.mp hh
  by_cases hn1 : Module.finrank F L = 1
  · have hj0 : j = 0 := by omega
    subst hj0; exact mem_scalar_of_pow_card_eq_self (by simpa using hv)
      (by simpa [hn1] using pow_card_pow_finrank (F := F) (a : L))
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ 1 (by omega)
    (by have := Module.finrank_pos (R := F) (M := L); omega)
    (by rw [h0, pow_one, zero_pow (by have := card_ge_two (F := F); omega)])
  have htr_eq (v : L) : (a : L) * algebraMap F L (Algebra.trace F L (β * v)) =
      algebraMap F L (Algebra.trace F L (β * ((a : L) * v ^ (Nat.card F ^ j)))) := by
    have hs := DFunLike.congr_fun hcomm v
    change h (traceTransvection F L β htr v) = traceTransvection F L β htr (h v) at hs
    rw [traceTransvection_apply, traceTransvection_apply, hv, hv,
      ← frobeniusLinearEquiv_pow_apply F L, map_add, map_smul, frobeniusLinearEquiv_pow_apply,
      frobeniusLinearEquiv_pow_apply, one_pow, Algebra.smul_def, mul_one, mul_add, Algebra.smul_def,
      mul_one] at hs
    exact add_left_cancel hs
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : L, Algebra.trace F L (β * v₀) ≠ 0 := by_contra fun hno ↦ by
    push Not at hno; exact hβ0 ((traceForm_nondegenerate F L).1 β fun v ↦ by simpa using hno v)
  let c : F := Algebra.trace F L (β * ((a : L) * v₀ ^ (Nat.card F ^ j))) *
    (Algebra.trace F L (β * v₀))⁻¹
  have ha_eq : (a : L) = algebraMap F L c := by
    rw [map_mul, map_inv₀, ← htr_eq v₀,
      mul_inv_cancel_right₀ ((map_ne_zero (algebraMap F L)).mpr hv₀)]
  have hc0 : c ≠ 0 := fun h0 ↦ a.ne_zero (by rw [ha_eq, h0, map_zero])
  have htr_v (v : L) : Algebra.trace F L (β * v) =
      Algebra.trace F L (β * v ^ (Nat.card F ^ j)) := by
    have h1 := htr_eq v
    rw [ha_eq, ← map_mul, ← Algebra.smul_def, mul_smul_comm, map_smul, smul_eq_mul] at h1
    exact mul_left_cancel₀ hc0 (FaithfulSMul.algebraMap_injective F L h1)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨Units.mk0 c hc0, by ext v; simp [hv v, Algebra.smul_def, ha_eq]⟩
  · exfalso; refine hβ (Module.finrank F L - j) (by omega) (by omega) (sub_eq_zero.mp
      ((traceForm_nondegenerate F L).1 _ fun v ↦ ?_)).symm
    rw [Algebra.traceForm_apply, sub_mul, map_sub, htr_v v,
      ← trace_pow_card_pow (Module.finrank F L - j) (β * v ^ (Nat.card F ^ j)), mul_pow,
      ← pow_mul, ← pow_add, Nat.add_sub_cancel' (le_of_lt hj), pow_card_pow_finrank, sub_self]

omit [Finite F] in
private lemma finrank_ker_sub_ge_of_conj_traceTransvection {β : L} {htr : Algebra.trace F L β = 0}
    {h h' : L ≃ₗ[F] L}
    (hconj : h * traceTransvection F L β htr = traceTransvection F L β htr * h') :
    Module.finrank F L - 2 ≤ Module.finrank F (LinearMap.ker (h.toLinearMap - h'.toLinearMap)) := by
  classical
  have hle : LinearMap.range (h.toLinearMap - h'.toLinearMap) ≤
      Submodule.span F ({(1 : L), h 1} : Set L) := by
    rintro _ ⟨v, rfl⟩; have hv := DFunLike.congr_fun hconj v
    change h (v + Algebra.trace F L (β * v) • (1 : L)) =
      h' v + Algebra.trace F L (β * h' v) • (1 : L) at hv
    rw [map_add, map_smul] at hv; change h v - h' v ∈ Submodule.span F ({(1 : L), h 1} : Set L)
    rw [show h v - h' v = Algebra.trace F L (β * h' v) • (1 : L) -
        Algebra.trace F L (β * v) • h 1 by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        congrArg (fun x ↦ x - h' v - Algebra.trace F L (β * v) • h 1) hv]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hrank : Module.finrank F (LinearMap.range (h.toLinearMap - h'.toLinearMap)) ≤ 2 :=
    (Submodule.finrank_mono hle).trans (by
      rw [← Finset.coe_singleton (h 1), ← Finset.coe_insert (1 : L)]
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two))
  have := LinearMap.finrank_range_add_finrank_ker (h.toLinearMap - h'.toLinearMap); omega

private lemma ker_sub_finrank_eq_of_ne {h h' : L ≃ₗ[F] L} (hne : h ≠ h')
    {a b : Lˣ} {j k : ℕ} (hj : j < Module.finrank F L) (hk : k < Module.finrank F L)
    (hh : ∀ v : L, h v = (a : L) * v ^ (Nat.card F ^ j))
    (hh' : ∀ v : L, h' v = (b : L) * v ^ (Nat.card F ^ k))
    (hker_ne : LinearMap.ker (h.toLinearMap - h'.toLinearMap) ≠ ⊥) :
    let m := (Module.finrank F L + j - k) % Module.finrank F L
    m ≠ 0 ∧ Module.finrank F (LinearMap.ker (h.toLinearMap - h'.toLinearMap)) =
      Nat.gcd m (Module.finrank F L) := by
  let _ : Fintype F := Fintype.ofFinite F; set n := Module.finrank F L
  obtain ⟨d, m, hm, hu⟩ := mem_linearSingerNormalizer_iff.mp
    ((linearSingerNormalizer F L).mul_mem
      ((linearSingerNormalizer F L).inv_mem (mem_linearSingerNormalizer_iff.mpr ⟨b, k, hk, hh'⟩))
      (mem_linearSingerNormalizer_iff.mpr ⟨a, j, hj, hh⟩))
  have hm_eq : m = (n + j - k) % n := by
    have hrel (v : L) : (a : L) * v ^ (Nat.card F ^ j) =
        ((b * d ^ (Nat.card F ^ k) : Lˣ) : L) * v ^ (Nat.card F ^ ((k + m) % n)) := by
      have h1 : h v = h' ((h'⁻¹ * h) v) := by simp
      rw [hh v, hh', hu, mul_pow, ← pow_mul, ← pow_add, add_comm m k,
        ← pow_card_pow_mod_finrank (k + m), ← mul_assoc] at h1
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using h1
    rw [(linearSingerNormalizer_repr_unique hj (Nat.mod_lt _ Module.finrank_pos) hrel).2,
      add_comm k m, mod_sub_add_cancel hm hk]
  have hker_eq : LinearMap.ker (h.toLinearMap - h'.toLinearMap) =
      PaperLib.SemilinearGroup.fixedSubmodule F d
        (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ m) := by
    ext v; have hiff : h v = h' v ↔ (h'⁻¹ * h) v = v :=
      ⟨fun h1 ↦ by change h'.symm (h v) = v; rw [h1, LinearEquiv.symm_apply_apply],
        fun h1 ↦ by have := congrArg h' h1; simpa using this⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, sub_eq_zero, hiff,
      PaperLib.SemilinearGroup.mem_fixedSubmodule_iff, hu v, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]
  have hm0 : m ≠ 0 := fun h0 ↦ by
    subst h0; have hd1 : d ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp (by ext v; simp [hu v, h1])).symm
    refine hker_ne (eq_bot_iff.mpr fun v hv ↦ ?_)
    rw [hker_eq, PaperLib.SemilinearGroup.mem_fixedSubmodule_iff, pow_zero, AlgEquiv.one_apply]
      at hv
    exact (mul_eq_zero.mp (by linear_combination hv : ((d : L) - 1) * v = 0)).resolve_left
      (sub_ne_zero.mpr fun h1 ↦ hd1 (Units.ext h1))
  dsimp only; rw [← hm_eq, hker_eq,
    (PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_div_orderOf F (hker_eq ▸ hker_ne)).2,
    orderOf_pow' _ hm0, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Nat.gcd_comm (Module.finrank F L) m,
    Nat.div_div_self (Nat.gcd_dvd_right m _) (Nat.ne_of_gt Module.finrank_pos)]
  exact ⟨hm0, rfl⟩

private lemma conj_traceTransvection_coeff_eq {β : L} {htr : Algebra.trace F L β = 0}
    {h h' : L ≃ₗ[F] L} {a b : Lˣ} {j k : ℕ}
    (hj : j < Module.finrank F L) (hk : k < Module.finrank F L)
    (hh : ∀ v : L, h v = (a : L) * v ^ (Nat.card F ^ j))
    (hh' : ∀ v : L, h' v = (b : L) * v ^ (Nat.card F ^ k))
    (hconj : h * traceTransvection F L β htr = traceTransvection F L β htr * h')
    (i : Fin (Module.finrank F L)) :
    (if i.1 = j then (a : L) else 0) + (a : L) * β ^ (Nat.card F ^ i.1) =
      (if i.1 = k then (b : L) else 0) +
        (β * (b : L)) ^ (Nat.card F ^ ((Module.finrank F L + i.1 - k) % Module.finrank F L)) := by
  let c : Fin (Module.finrank F L) → L := fun t ↦
    ((if t.1 = j then (a : L) else 0) + (a : L) * β ^ (Nat.card F ^ t.1)) -
      ((if t.1 = k then (b : L) else 0) +
        (β * (b : L)) ^ (Nat.card F ^ ((Module.finrank F L + t.1 - k) % Module.finrank F L)))
  refine sub_eq_zero.mp (frob_linear_combination_eq_zero (c := c) (fun v ↦ ?_) i)
  have hv := DFunLike.congr_fun hconj v
  change h (traceTransvection F L β htr v) = traceTransvection F L β htr (h' v) at hv
  rw [traceTransvection_apply, traceTransvection_apply, hh, hh',
    ← frobeniusLinearEquiv_pow_apply F L, map_add, map_smul, frobeniusLinearEquiv_pow_apply,
    frobeniusLinearEquiv_pow_apply, one_pow, Algebra.smul_def, mul_one, mul_add, Algebra.smul_def,
    mul_one, FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow] at hv
  have hsingle (x : L) (r : ℕ) (hr : r < Module.finrank F L) : x * v ^ (Nat.card F ^ r) =
      ∑ t : Fin (Module.finrank F L), (if t.1 = r then x else 0) * v ^ (Nat.card F ^ t.1) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ (if t = r then x else 0) * v ^ (Nat.card F ^ t)),
      Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_range.mpr hr)).elim)]
    simp
  have hsum_lhs : (a : L) * v ^ (Nat.card F ^ j) +
      (a : L) * ∑ t ∈ Finset.range (Module.finrank F L), (β * v) ^ (Nat.card F ^ t) =
      ∑ t : Fin (Module.finrank F L),
        ((if t.1 = j then (a : L) else 0) + (a : L) * β ^ (Nat.card F ^ t.1)) *
          v ^ (Nat.card F ^ t.1) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← hsingle _ j hj, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, mul_assoc])
  have hsum_rhs : (b : L) * v ^ (Nat.card F ^ k) +
      ∑ t ∈ Finset.range (Module.finrank F L),
        (β * ((b : L) * v ^ (Nat.card F ^ k))) ^ (Nat.card F ^ t) =
      ∑ t : Fin (Module.finrank F L), ((if t.1 = k then (b : L) else 0) +
        (β * (b : L)) ^ (Nat.card F ^ ((Module.finrank F L + t.1 - k) % Module.finrank F L))) *
          v ^ (Nat.card F ^ t.1) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← hsingle _ k hk, ← Fin.sum_univ_eq_sum_range]
    congr 1
    let f : Fin (Module.finrank F L) → Fin (Module.finrank F L) :=
      fun t ↦ ⟨(t.1 + k) % Module.finrank F L, Nat.mod_lt _ Module.finrank_pos⟩
    refine Fintype.sum_bijective f (Finite.injective_iff_bijective.mp fun t₁ t₂ h ↦ Fin.ext <| by
      have h1 : (t₁.1 + k) % Module.finrank F L = (t₂.1 + k) % Module.finrank F L :=
        congrArg Fin.val h
      rw [← mod_sub_add_cancel t₁.2 hk, ← mod_sub_add_cancel t₂.2 hk, h1]) _ _ fun t ↦ ?_
    simp only [f, mod_sub_add_cancel t.2 hk, ← mul_assoc, mul_pow, ← pow_mul, ← pow_add,
      add_comm k t.1, pow_card_pow_mod_finrank (t.1 + k)]
  simp only [c, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]; rw [← hsum_lhs, ← hsum_rhs]; exact hv

private lemma exists_two_conj_inf_eq_center_of_traceTransvection
    {β₁ β₂ : L} (htr₁ : Algebra.trace F L β₁ = 0) (htr₂ : Algebra.trace F L β₂ = 0)
    (hprim₁ : ∀ t : ℕ, 0 < t → t < Module.finrank F L → β₁ ^ (Nat.card F ^ t) ≠ β₁)
    (hprim₂ : ∀ t : ℕ, 0 < t → t < Module.finrank F L → β₂ ^ (Nat.card F ^ t) ≠ β₂)
    (hcontra : ∀ {h h₁ h₂ : L ≃ₗ[F] L},
      h ∈ linearSingerNormalizer F L → h₁ ∈ linearSingerNormalizer F L →
      h₂ ∈ linearSingerNormalizer F L → h ≠ h₁ → h ≠ h₂ →
      h * traceTransvection F L β₁ htr₁ = traceTransvection F L β₁ htr₁ * h₁ →
      h * traceTransvection F L β₂ htr₂ = traceTransvection F L β₂ htr₂ * h₂ → False) :
    ∃ g₁ g₂ : L ≃ₗ[F] L,
      linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (L ≃ₗ[F] L) := by
  let g₁ := traceTransvection F L β₁ htr₁; let g₂ := traceTransvection F L β₂ htr₂
  refine ⟨g₁, g₂, le_antisymm ?_ (le_inf (le_inf ((scalarLinearEquivSubgroup_eq_center F L) ▸
    scalarLinearEquivSubgroup_le_linearSingerNormalizer F L)
    (center_le_map_conj_linearSingerNormalizer g₁)) (center_le_map_conj_linearSingerNormalizer g₂))⟩
  rintro h ⟨⟨hh, h₁, hh₁, hconj₁⟩, h₂, hh₂, hconj₂⟩; rw [← scalarLinearEquivSubgroup_eq_center]
  have hcomm₁ : h * g₁ = g₁ * h₁ := by have : g₁ * h₁ * g₁⁻¹ = h := hconj₁; rw [← this]; group
  have hcomm₂ : h * g₂ = g₂ * h₂ := by have : g₂ * h₂ * g₂⁻¹ = h := hconj₂; rw [← this]; group
  by_cases heq₁ : h = h₁
  · subst heq₁; exact mem_scalar_of_commute_traceTransvection hprim₁ hh hcomm₁
  by_cases heq₂ : h = h₂
  · subst heq₂; exact mem_scalar_of_commute_traceTransvection hprim₂ hh hcomm₂
  exact (hcontra hh hh₁ hh₂ heq₁ heq₂ hcomm₁ hcomm₂).elim

end TraceTransvection

section BaseSizeHighDegree

variable (F L : Type*) [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- Single-conjugate theorem for $[L : F] \ge 5$: there exists $g \in (L \simeq_F L)$ such that
`SingerCycle.linearSingerNormalizer` $F\ L$ intersected with its $g$-conjugate equals
`Subgroup.center (L ≃ₗ[F] L)`. -/
theorem exists_conj_inf_linearSingerNormalizer_eq_center_of_five_le
    (hn : 5 ≤ Module.finrank F L) :
    ∃ g : L ≃ₗ[F] L,
      linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g).toMonoidHom =
          Subgroup.center (L ≃ₗ[F] L) := by
  obtain ⟨β, htr, hβ⟩ := exists_trace_eq_zero_and_forall_frob_ne (F := F) (L := L) (by omega)
  let g := traceTransvection F L β htr
  refine ⟨g, le_antisymm ?_ (le_inf ((scalarLinearEquivSubgroup_eq_center F L) ▸
    scalarLinearEquivSubgroup_le_linearSingerNormalizer F L)
    (center_le_map_conj_linearSingerNormalizer g))⟩
  rintro h ⟨hh, h', hh', hconj⟩; rw [← scalarLinearEquivSubgroup_eq_center]
  have hcomm_eq : h * g = g * h' := by have : g * h' * g⁻¹ = h := hconj; rw [← this]; group
  by_cases hne : h = h'
  · subst hne; exact mem_scalar_of_commute_traceTransvection hβ hh hcomm_eq
  · exfalso; obtain ⟨a, j, hj, hh_v⟩ := mem_linearSingerNormalizer_iff.mp hh
    obtain ⟨b, k, hk, hh'_v⟩ := mem_linearSingerNormalizer_iff.mp hh'
    have hge := finrank_ker_sub_ge_of_conj_traceTransvection hcomm_eq
    obtain ⟨hm0, hdim⟩ := ker_sub_finrank_eq_of_ne hne hj hk hh_v hh'_v
      fun hbot ↦ by rw [hbot, finrank_bot] at hge; omega
    set m := (Module.finrank F L + j - k) % Module.finrank F L
    have hlt : Nat.gcd m (Module.finrank F L) < Module.finrank F L :=
      (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hm0)).trans_lt (Nat.mod_lt _ Module.finrank_pos)
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_right m (Module.finrank F L)
    have hge' : Module.finrank F L ≤ m.gcd (Module.finrank F L) + 2 := by omega
    have : 2 ≤ r := by nlinarith
    nlinarith

end BaseSizeHighDegree

section BaseSizeDegreeFourAndThree

variable (F L : Type*) [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- Two-conjugate theorem for $[L : F] = 4$: there exist $g_1, g_2 \in (L \simeq_F L)$ such that
the intersection of `SingerCycle.linearSingerNormalizer` $F\ L$ with its $g_1$- and $g_2$-conjugates
equals `Subgroup.center (L ≃ₗ[F] L)`. -/
theorem exists_two_conj_inf_linearSingerNormalizer_eq_center_of_eq_four
    (hn : Module.finrank F L = 4) :
    ∃ g₁ g₂ : L ≃ₗ[F] L,
      linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (L ≃ₗ[F] L) := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have hq : 2 ≤ Nat.card F := card_ge_two
  let K₀ : Finset L := Finset.univ.filter fun x : L ↦ Algebra.trace F L x = 0
  let E₂ : Finset L := Finset.univ.filter fun x : L ↦ x ^ (Nat.card F ^ 2) = x
  have hK₀ : K₀.card = Nat.card F ^ 3 := by
    simpa [hn] using card_filter_trace_eq_zero (F := F) (L := L)
  have hE₂ : E₂.card ≤ Nat.card F ^ 2 := card_fixed_pow_le (by omega)
  obtain ⟨β₁, hβ₁K₀, hβ₁E₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hE₂.trans_lt ((Nat.pow_lt_pow_right (by omega) (by omega)).trans_eq hK₀.symm))
  have hβ₁_nE₂ : β₁ ^ (Nat.card F ^ 2) ≠ β₁ := fun h ↦
    hβ₁E₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hβ₁_ne0 : β₁ ≠ 0 := fun h0 ↦ hβ₁_nE₂ (by rw [h0, zero_pow (by positivity)])
  let E₂_mul : Finset L := E₂.image (β₁ * ·)
  obtain ⟨β₂, hβ₂K₀, hβ₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have h0E : (0 : L) ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_pow (by positivity)⟩
    have : 1 ≤ (E₂ ∩ E₂_mul).card := Finset.one_le_card.mpr ⟨0, Finset.mem_inter.mpr
      ⟨h0E, Finset.mem_image.mpr ⟨0, h0E, mul_zero β₁⟩⟩⟩
    have := Finset.card_union_add_card_inter E₂ E₂_mul; have : E₂_mul.card ≤ E₂.card :=
      Finset.card_image_le
    have : 2 * Nat.card F ^ 2 ≤ Nat.card F ^ 3 := by
      rw [show Nat.card F ^ 3 = Nat.card F * Nat.card F ^ 2 by ring]
      exact Nat.mul_le_mul_right _ hq
    omega : (E₂ ∪ E₂_mul).card < K₀.card)
  have hβ₂_nE₂ : β₂ ^ (Nat.card F ^ 2) ≠ β₂ := fun h ↦
    hβ₂_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hratio_nE₂ : (β₂ / β₁) ^ (Nat.card F ^ 2) ≠ β₂ / β₁ := fun h ↦
    hβ₂_not (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨β₂ / β₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, mul_div_cancel₀ β₂ hβ₁_ne0⟩))
  have hprim (β : L) (h2 : β ^ (Nat.card F ^ 2) ≠ β) (t : ℕ) (ht0 : 0 < t)
      (htn : t < Module.finrank F L) (hfix : β ^ (Nat.card F ^ t) = β) : False := by
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
    · have h := congrArg (frobRingHom (F := F) 1) hfix
      rw [frobRingHom_pow_card_pow, hn, frobRingHom_one_apply] at h
      exact h2 (h.trans (by simpa using hfix))
    · exact h2 hfix
    · have h := congrArg (frobRingHom (F := F) 3) hfix
      rw [frobRingHom_pow_card_pow, hn, frobRingHom_apply] at h; exact h2 (h.trans hfix)
  refine exists_two_conj_inf_eq_center_of_traceTransvection (Finset.mem_filter.mp hβ₁K₀).2
    (Finset.mem_filter.mp hβ₂K₀).2 (hprim β₁ hβ₁_nE₂) (hprim β₂ hβ₂_nE₂) ?_
  intro h h₁ h₂ hh hh₁ hh₂ heq₁ heq₂ hcomm₁ hcomm₂
  obtain ⟨a, j, hj, hh_v⟩ := mem_linearSingerNormalizer_iff.mp hh
  have hstep (β : L) (htr : Algebra.trace F L β = 0) (h' : L ≃ₗ[F] L) (hβ0 : β ≠ 0) (hne : h ≠ h')
      (hh' : h' ∈ linearSingerNormalizer F L)
      (hcomm : h * traceTransvection F L β htr = traceTransvection F L β htr * h') :
      (a : L) * β ^ (Nat.card F ^ ((j + 3) % 4)) = -((a : L) ^ Nat.card F) * β ^ Nat.card F ∧
        β ^ (Nat.card F ^ ((j + 2) % 4)) + β = -1 := by
    obtain ⟨b, k, hk, hh'_v⟩ := mem_linearSingerNormalizer_iff.mp hh'
    have hge := finrank_ker_sub_ge_of_conj_traceTransvection hcomm
    obtain ⟨hm0, hdim⟩ := ker_sub_finrank_eq_of_ne hne hj hk hh_v hh'_v
      fun hbot ↦ by rw [hbot, finrank_bot] at hge; omega
    set m := (Module.finrank F L + j - k) % Module.finrank F L
    have hk_eq : k = (j + 2) % 4 := by
      have hm_lt : m < 4 := by rw [← hn]; exact Nat.mod_lt _ Module.finrank_pos
      have hm2 : m = 2 := by
        rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with hm1 | hm2 | hm3
        · rw [hm1, hn, show Nat.gcd 1 4 = 1 by decide] at hdim; rw [hn] at hge; omega
        · exact hm2
        · rw [hm3, hn, show Nat.gcd 3 4 = 1 by decide] at hdim; rw [hn] at hge; omega
      have : (4 + j - k) % 4 = 2 := by simpa [m, hn] using hm2
      omega
    have hc (r : ℕ) (hr : r < 4) := by
      simpa only [hn] using conj_traceTransvection_coeff_eq hj hk hh_v hh'_v hcomm ⟨r, by omega⟩
    have heq0 : (a : L) + (a : L) * β ^ (Nat.card F ^ j) = (β * (b : L)) ^ (Nat.card F ^ 2) := by
      simpa [show j ≠ k by omega, show (4 + j - k) % 4 = 2 by omega] using hc j (by omega)
    have heq1 : (a : L) * β ^ (Nat.card F ^ ((j + 1) % 4)) = (β * (b : L)) ^ (Nat.card F ^ 3) := by
      simpa [show (j + 1) % 4 ≠ j by omega, show (j + 1) % 4 ≠ k by omega,
        show (4 + (j + 1) % 4 - k) % 4 = 3 by omega] using hc ((j + 1) % 4) (by omega)
    have heq2 : (a : L) * β ^ (Nat.card F ^ ((j + 2) % 4)) = (b : L) + β * (b : L) := by
      simpa [show (j + 2) % 4 ≠ j by omega, hk_eq,
        show (4 + (j + 2) % 4 - k) % 4 = 0 by omega] using hc ((j + 2) % 4) (by omega)
    have heq3 : (a : L) * β ^ (Nat.card F ^ ((j + 3) % 4)) = (β * (b : L)) ^ (Nat.card F ^ 1) := by
      simpa [show (j + 3) % 4 ≠ j by omega, show (j + 3) % 4 ≠ k by omega,
        show (4 + (j + 3) % 4 - k) % 4 = 1 by omega] using hc ((j + 3) % 4) (by omega)
    have ha2 : (a : L) ^ (Nat.card F ^ 2) = (a : L) := by
      have h3sq := congrArg (frobRingHom (F := F) 2) heq3
      rw [map_mul, frobRingHom_apply, frobRingHom_pow_card_pow, frobRingHom_pow_card_pow, hn,
        show ((j + 3) % 4 + 2) % 4 = (j + 1) % 4 by omega, ← heq1] at h3sq
      exact mul_right_cancel₀ (pow_ne_zero _ hβ0) h3sq
    have hb_eq : (b : L) = -(a : L) := by
      have h0sq := congrArg (frobRingHom (F := F) 2) heq0
      rw [map_add, map_mul, frobRingHom_apply, frobRingHom_pow_card_pow, frobRingHom_pow_card_pow,
        hn, ha2, show (2 + 2) % 4 = 0 by decide, pow_zero, pow_one, heq2] at h0sq
      exact eq_neg_of_add_eq_zero_right (by linear_combination h0sq)
    refine ⟨?_, ?_⟩
    · rw [hb_eq, pow_one] at heq3
      rw [heq3, mul_neg, ← frobRingHom_one_apply (F := F), map_neg, map_mul, frobRingHom_one_apply,
        frobRingHom_one_apply, neg_mul, mul_comm (β ^ Nat.card F)]
    · rw [hb_eq] at heq2
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination heq2 :
        (a : L) * (β ^ (Nat.card F ^ ((j + 2) % 4)) + β + 1) = 0)).resolve_left a.ne_zero)
  obtain ⟨h1_eq, h1_sum⟩ := hstep β₁ (Finset.mem_filter.mp hβ₁K₀).2 h₁ hβ₁_ne0 heq₁ hh₁ hcomm₁
  obtain ⟨h2_eq, _⟩ := hstep β₂ (Finset.mem_filter.mp hβ₂K₀).2 h₂
    (fun h0 ↦ hβ₂_nE₂ (by rw [h0, zero_pow (by positivity)])) heq₂ hh₂ hcomm₂
  by_cases hj2 : j = 2
  · subst hj2; simp only [show (2 + 2) % 4 = 0 by decide, pow_zero, pow_one] at h1_sum
    have h2β : (2 : L) * β₁ = -1 := by rw [two_mul]; exact h1_sum
    have h2β_sq : (2 : L) * β₁ ^ (Nat.card F ^ 2) = -1 := by
      have h1 := congrArg (frobRingHom (F := F) 2) h2β
      rwa [map_mul, map_ofNat, map_neg, map_one, frobRingHom_apply] at h1
    by_cases hchar2 : (2 : L) = 0
    · rw [hchar2, zero_mul] at h2β; exact one_ne_zero (neg_eq_zero.mp h2β.symm)
    · exact hβ₁_nE₂ (mul_left_cancel₀ hchar2 (h2β_sq.trans h2β.symm))
  · have hr : (β₂ / β₁) ^ (Nat.card F ^ ((j + 3) % 4)) = (β₂ / β₁) ^ (Nat.card F ^ 1) := by
      rw [pow_one, div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hβ₁_ne0) (pow_ne_zero _ hβ₁_ne0)]
      have := mul_left_cancel₀ a.ne_zero (by
        linear_combination β₂ ^ Nat.card F * h1_eq - β₁ ^ Nat.card F * h2_eq :
        (a : L) * (β₁ ^ (Nat.card F ^ ((j + 3) % 4)) * β₂ ^ Nat.card F) =
          (a : L) * (β₂ ^ (Nat.card F ^ ((j + 3) % 4)) * β₁ ^ Nat.card F))
      linear_combination -this
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 3) with rfl | rfl | rfl
    · have h := congrArg (frobRingHom (F := F) 1) hr
      simp only [frobRingHom_pow_card_pow, hn] at h; exact hratio_nE₂ (by simpa using h.symm)
    · have h := congrArg (frobRingHom (F := F) 1) hr
      simp only [frobRingHom_pow_card_pow, hn] at h
      have h1 : (β₂ / β₁) ^ (Nat.card F ^ 2) = (β₂ / β₁) ^ Nat.card F := by simpa using h.symm
      exact hratio_nE₂ (h1.trans (by simpa using hr.symm))
    · have h := congrArg (frobRingHom (F := F) 3) hr
      simp only [frobRingHom_pow_card_pow, hn] at h; exact hratio_nE₂ (hr.trans (by simpa using h))

/-- Two-conjugate theorem for $[L : F] = 3$: there exist $g_1, g_2 \in (L \simeq_F L)$ such that
the intersection of `SingerCycle.linearSingerNormalizer` $F\ L$ with its $g_1$- and $g_2$-conjugates
equals `Subgroup.center (L ≃ₗ[F] L)`. -/
theorem exists_two_conj_inf_linearSingerNormalizer_eq_center_of_eq_three
    (hn : Module.finrank F L = 3) :
    ∃ g₁ g₂ : L ≃ₗ[F] L,
      linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (L ≃ₗ[F] L) := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have hq : 2 ≤ Nat.card F := card_ge_two
  let K₀ : Finset L := Finset.univ.filter fun x : L ↦ Algebra.trace F L x = 0
  let E₁ : Finset L := Finset.univ.filter fun x : L ↦ x ^ Nat.card F = x
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hβ_ne⟩ := Finset.one_lt_card.mp (by
    have hK₀ : K₀.card = Nat.card F ^ 2 := by
      simpa [hn] using card_filter_trace_eq_zero (F := F) (L := L)
    have hE₁ : E₁.card ≤ Nat.card F := by
      simpa only [pow_one] using card_fixed_pow_le (F := F) (L := L) (k := 1) le_rfl
    have := Finset.le_card_sdiff E₁ K₀; have : Nat.card F + 2 ≤ Nat.card F ^ 2 := by nlinarith
    omega : 1 < (K₀ \ E₁).card)
  have hβ₁_nE : β₁ ^ Nat.card F ≠ β₁ := fun h ↦
    (Finset.mem_sdiff.mp hβ₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hβ₂_nE : β₂ ^ Nat.card F ≠ β₂ := fun h ↦
    (Finset.mem_sdiff.mp hβ₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hprim (β : L) (h1 : β ^ Nat.card F ≠ β) (t : ℕ) (ht0 : 0 < t)
      (htn : t < Module.finrank F L) (hfix : β ^ (Nat.card F ^ t) = β) : False := by
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · exact h1 (by simpa using hfix)
    · have h := congrArg (frobRingHom (F := F) 1) hfix
      rw [frobRingHom_pow_card_pow, hn, frobRingHom_one_apply] at h
      exact h1 (by simpa using h.symm)
  have hstep1 {h h' : L ≃ₗ[F] L} {a b : Lˣ} {j k : ℕ} (hj : j < Module.finrank F L)
      (hk : k < Module.finrank F L) (hh_v : ∀ v : L, h v = (a : L) * v ^ (Nat.card F ^ j))
      (hh'_v : ∀ v : L, h' v = (b : L) * v ^ (Nat.card F ^ k)) (hk_eq : k = (j + 1) % 3)
      {β : L} {htr : Algebra.trace F L β = 0} (hβ1 : β ^ Nat.card F ≠ β)
      (hcomm : h * traceTransvection F L β htr = traceTransvection F L β htr * h') :
      j = 1 ∧ ((a : L) ^ Nat.card F - (a : L)) * β ^ Nat.card F = (a : L) := by
    have hβ0 : β ≠ 0 := fun h0 ↦ hβ1 (by rw [h0, zero_pow (by omega)])
    have hc (r : ℕ) (hr : r < 3) := by
      simpa only [hn] using conj_traceTransvection_coeff_eq hj hk hh_v hh'_v hcomm ⟨r, by omega⟩
    have heq0 : (a : L) + (a : L) * β ^ (Nat.card F ^ j) = (β * (b : L)) ^ (Nat.card F ^ 2) := by
      simpa [show j ≠ k by omega, show (3 + j - k) % 3 = 2 by omega] using hc j (by omega)
    have heq1 : (a : L) * β ^ (Nat.card F ^ ((j + 1) % 3)) = (b : L) + β * (b : L) := by
      simpa [show (j + 1) % 3 ≠ j by omega, hk_eq,
        show (3 + (j + 1) % 3 - k) % 3 = 0 by omega] using hc ((j + 1) % 3) (by omega)
    have heq2 : (a : L) * β ^ (Nat.card F ^ ((j + 2) % 3)) = (β * (b : L)) ^ (Nat.card F ^ 1) := by
      simpa [show (j + 2) % 3 ≠ j by omega, show (j + 2) % 3 ≠ k by omega,
        show (3 + (j + 2) % 3 - k) % 3 = 1 by omega] using hc ((j + 2) % 3) (by omega)
    have hrel1 : ((a : L) ^ Nat.card F - (a : L)) * β ^ (Nat.card F ^ j) = (a : L) := by
      have h2q := congrArg (frobRingHom (F := F) 1) heq2
      rw [map_mul, frobRingHom_one_apply, frobRingHom_pow_card_pow, frobRingHom_pow_card_pow, hn,
        show ((j + 2) % 3 + 1) % 3 = j by omega, ← heq0] at h2q; linear_combination h2q
    have hrel2 : ((a : L) ^ Nat.card F - (a : L)) * β ^ Nat.card F = (a : L) := by
      have h2q2 := congrArg (frobRingHom (F := F) 2) heq2
      rw [map_mul, frobRingHom_apply, frobRingHom_pow_card_pow, frobRingHom_pow_card_pow, hn,
        show ((j + 2) % 3 + 2) % 3 = (j + 1) % 3 by omega, show (1 + 2) % 3 = 0 by decide,
        pow_zero, pow_one] at h2q2
      have haβq := congrArg (frobRingHom (F := F) 1) (mul_right_cancel₀ (pow_ne_zero _ hβ0) (by
        linear_combination β * heq1 - (1 + β) * h2q2 :
        (a : L) * β * β ^ (Nat.card F ^ ((j + 1) % 3)) =
          (a : L) ^ (Nat.card F ^ 2) * (1 + β) * β ^ (Nat.card F ^ ((j + 1) % 3))))
      rw [map_mul, map_mul, map_add, map_one, frobRingHom_pow_card_pow, frobRingHom_one_apply,
        frobRingHom_one_apply, hn, show (2 + 1) % 3 = 0 by decide, pow_zero, pow_one] at haβq
      linear_combination haβq
    have hβ_eq : β ^ (Nat.card F ^ j) = β ^ (Nat.card F ^ 1) := by
      rw [pow_one]; exact mul_left_cancel₀ (fun h0 ↦ a.ne_zero (by rw [← hrel2, h0, zero_mul]))
        (hrel1.trans hrel2.symm)
    refine ⟨?_, hrel2⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact absurd (by simpa using hβ_eq.symm) hβ1
    · rfl
    · have h := congrArg (frobRingHom (F := F) 1) hβ_eq
      simp only [frobRingHom_pow_card_pow, hn] at h
      exact absurd (by simpa using h.symm) (hprim β hβ1 2 (by omega) (by omega))
  refine exists_two_conj_inf_eq_center_of_traceTransvection
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ₁).1).2
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ₂).1).2 (hprim β₁ hβ₁_nE) (hprim β₂ hβ₂_nE) ?_
  intro h h₁ h₂ hh hh₁ hh₂ heq₁ heq₂ hcomm₁ hcomm₂
  obtain ⟨a, j, hj, hh_v⟩ := mem_linearSingerNormalizer_iff.mp hh
  obtain ⟨a', j', hj', hinv_v⟩ := mem_linearSingerNormalizer_iff.mp
    ((linearSingerNormalizer F L).inv_mem hh)
  have hinv_exp (x : L ≃ₗ[F] L) (u u' : Lˣ) (r r' : ℕ) (hr : r < 3) (hr' : r' < 3)
      (hx : ∀ v : L, x v = (u : L) * v ^ (Nat.card F ^ r))
      (hx' : ∀ v : L, x⁻¹ v = (u' : L) * v ^ (Nat.card F ^ r')) : r' = (3 - r) % 3 := by
    have hrel (v : L) : (1 : Lˣ) * v ^ (Nat.card F ^ 0) =
        ((u * u' ^ (Nat.card F ^ r) : Lˣ) : L) * v ^ (Nat.card F ^ ((r + r') % 3)) := by
      have h1 : v = x (x⁻¹ v) := by simp
      rw [hx, hx', mul_pow, ← pow_mul, ← pow_add, add_comm r' r,
        ← pow_card_pow_mod_finrank (r + r'), hn, ← mul_assoc] at h1
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using h1
    have := (linearSingerNormalizer_repr_unique (by omega : 0 < Module.finrank F L)
      (by omega : (r + r') % 3 < Module.finrank F L) hrel).2; omega
  have hj'e := hinv_exp h a a' j j' (by omega) (by omega) hh_v hinv_v
  have hstep (β : L) (htr : Algebra.trace F L β = 0) (h' : L ≃ₗ[F] L) (hβ1 : β ^ Nat.card F ≠ β)
      (hne : h ≠ h') (hh' : h' ∈ linearSingerNormalizer F L)
      (hcomm : h * traceTransvection F L β htr = traceTransvection F L β htr * h') :
      (j = 1 ∧ ((a : L) ^ Nat.card F - a) * β ^ Nat.card F = a) ∨
        (j' = 1 ∧ ((a' : L) ^ Nat.card F - a') * β ^ Nat.card F = a') := by
    obtain ⟨b, k, hk, hh'_v⟩ := mem_linearSingerNormalizer_iff.mp hh'
    have hge := finrank_ker_sub_ge_of_conj_traceTransvection hcomm
    obtain ⟨hm0, _⟩ := ker_sub_finrank_eq_of_ne hne hj hk hh_v hh'_v
      fun hbot ↦ by rw [hbot, finrank_bot] at hge; omega
    have hjk : j ≠ k := fun heq ↦ hm0 (by rw [heq, Nat.add_sub_cancel, Nat.mod_self])
    rcases (by omega : k = (j + 1) % 3 ∨ k = (j + 2) % 3) with hk_eq | hk_eq
    · exact Or.inl (hstep1 hj hk hh_v hh'_v hk_eq hβ1 hcomm)
    · obtain ⟨b', k', hk', hinv'_v⟩ := mem_linearSingerNormalizer_iff.mp
        ((linearSingerNormalizer F L).inv_mem hh')
      have hk'e := hinv_exp h' b b' k k' (by omega) (by omega) hh'_v hinv'_v
      have hcomm_inv : h⁻¹ * traceTransvection F L β htr = traceTransvection F L β htr * h'⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hcomm, mul_assoc, mul_inv_cancel, mul_one]
      exact Or.inr (hstep1 hj' hk' hinv_v hinv'_v (by omega) hβ1 hcomm_inv)
  rcases hstep β₁ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ₁).1).2 h₁ hβ₁_nE heq₁ hh₁ hcomm₁
      with ⟨hj1, h1⟩ | ⟨hj1, h1⟩ <;>
    rcases hstep β₂ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ₂).1).2 h₂ hβ₂_nE heq₂ hh₂ hcomm₂
      with ⟨hj2, h2⟩ | ⟨hj2, h2⟩
  · exact hβ_ne ((frobeniusLinearEquiv F L).injective (by
      simpa using mul_left_cancel₀ (fun h0 ↦ a.ne_zero (by rw [← h1, h0, zero_mul]))
        (h1.trans h2.symm)))
  · omega
  · omega
  · exact hβ_ne ((frobeniusLinearEquiv F L).injective (by
      simpa using mul_left_cancel₀ (fun h0 ↦ a'.ne_zero (by rw [← h1, h0, zero_mul]))
        (h1.trans h2.symm)))

end BaseSizeDegreeFourAndThree

section BaseSizeDegreeTwoAndUnified

private lemma exists_two_conj_inf_le_normalCore_of_index_le_three {G : Type*} [Group G]
    {H : Subgroup G} (hidx : H.index ≤ 3) (hfin : H.index ≠ 0) :
    ∃ g₁ g₂ : G,
      H ⊓ H.map (MulAut.conj g₁).toMonoidHom ⊓ H.map (MulAut.conj g₂).toMonoidHom ≤
        H.normalCore := by
  classical
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by rwa [← Subgroup.index_eq_card])
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard : Fintype.card (G ⧸ H) ≤ 3 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx
  let e := Fintype.equivFin (G ⧸ H)
  let f : Fin 3 → G ⧸ H :=
    fun i ↦ e.symm ⟨i.1 % Fintype.card (G ⧸ H), Nat.mod_lt _ Fintype.card_pos⟩
  have hf : ∀ q : G ⧸ H, q = f 0 ∨ q = f 1 ∨ q = f 2 := fun q ↦ by
    have hlt := (e q).2
    have hmk (i : Fin 3) (hi : (e q).1 = i.1) : q = f i :=
      (e.symm_apply_apply q).symm.trans <| congrArg e.symm <| Fin.ext <| by
        change (e q).1 = i.1 % Fintype.card (G ⧸ H)
        rw [hi, Nat.mod_eq_of_lt (by omega)]
    rcases (by omega : (e q).1 = 0 ∨ (e q).1 = 1 ∨ (e q).1 = 2) with h | h | h
    · exact Or.inl (hmk 0 h)
    · exact Or.inr (Or.inl (hmk 1 h))
    · exact Or.inr (Or.inr (hmk 2 h))
  obtain ⟨q₁, q₂, hcov⟩ : ∃ q₁ q₂ : G ⧸ H,
      ∀ q : G ⧸ H, q = QuotientGroup.mk (1 : G) ∨ q = q₁ ∨ q = q₂ := by
    rcases hf (QuotientGroup.mk 1) with h0 | h1 | h2
    · exact ⟨f 1, f 2, fun q ↦ by rw [h0]; exact hf q⟩
    · exact ⟨f 0, f 2, fun q ↦ by rcases hf q with h | h | h <;> simp [h, h1]⟩
    · exact ⟨f 0, f 1, fun q ↦ by rcases hf q with h | h | h <;> simp [h, h2]⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  refine ⟨g₁, g₂, Subgroup.normalCore_eq_iInf_map_conj H ▸ le_iInf fun g ↦ ?_⟩
  have hcoset (x y : G) (hxy : (x : G ⧸ H) = (y : G ⧸ H)) :
      H.map (MulAut.conj x : G →* G) = H.map (MulAut.conj y : G →* G) := by
    have hm : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hxy.symm
    ext z; simp only [Subgroup.mem_map]
    exact ⟨fun ⟨h, hh, hz⟩ ↦ ⟨(y⁻¹ * x) * h * (y⁻¹ * x)⁻¹,
        H.mul_mem (H.mul_mem hm hh) (H.inv_mem hm), by
          change y * _ * y⁻¹ = z; rw [← hz]; change y * _ * y⁻¹ = x * h * x⁻¹; group⟩,
      fun ⟨h, hh, hz⟩ ↦ ⟨(y⁻¹ * x)⁻¹ * h * (y⁻¹ * x),
        H.mul_mem (H.mul_mem (H.inv_mem hm) hh) hm, by
          change x * _ * x⁻¹ = z; rw [← hz]; change x * _ * x⁻¹ = y * h * y⁻¹; group⟩⟩
  rcases hcov (g : G ⧸ H) with h0 | h1 | h2
  · rw [hcoset g 1 h0, show H.map (MulAut.conj (1 : G) : G →* G) = H by ext z; simp]
    exact inf_le_left.trans inf_le_left
  · rw [hcoset g g₁ h1]; exact inf_le_left.trans inf_le_right
  · rw [hcoset g g₂ h2]; exact inf_le_right

variable (F L : Type*) [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- Two-conjugate theorem for $[L : F] = 2$: there exist $g_1, g_2 \in (L \simeq_F L)$ such that
the intersection of `SingerCycle.linearSingerNormalizer` $F\ L$ with its $g_1$- and $g_2$-conjugates
is contained in `Subgroup.normalCore` of `SingerCycle.linearSingerNormalizer` $F\ L$. -/
theorem exists_two_conj_inf_linearSingerNormalizer_le_normalCore_of_eq_two
    (hn : Module.finrank F L = 2) :
    ∃ g₁ g₂ : L ≃ₗ[F] L,
      linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₂).toMonoidHom ≤
          (linearSingerNormalizer F L).normalCore := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have hq : 2 ≤ Nat.card F := card_ge_two
  by_cases hq3 : Nat.card F ≤ 3
  · have hcardL : Fintype.card L = Nat.card F ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := F), hn, Nat.card_eq_fintype_card]
    let b : Module.Basis (Fin 2) F L := (Module.finBasis F L).reindex (finCongr hn)
    let T := Σ u : {x : L // x ≠ 0}, {v : L // v ∉ Submodule.span F ({u.1} : Set L)}
    let φ : (L ≃ₗ[F] L) → T := fun g ↦
      ⟨⟨g (b 0), (map_ne_zero_iff g g.injective).mpr (b.ne_zero 0)⟩, ⟨g (b 1), fun hmem ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        simpa [Module.Basis.repr_self] using DFunLike.congr_fun (b.repr.map_eq_zero_iff.mpr
          (sub_eq_zero.mpr (g.injective (by rw [map_smul, hc] : g (b 1) = g (c • b 0))))) 1⟩⟩
    have hGL_le : Nat.card (L ≃ₗ[F] L) ≤ (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
      refine (Nat.card_le_card_of_injective φ fun g₁ g₂ heq ↦ LinearEquiv.toLinearMap_injective
        (b.ext fun i ↦ by
          fin_cases i
          · exact congrArg (fun t : T ↦ t.1.1) heq
          · exact congrArg (fun t : T ↦ t.2.1) heq)).trans_eq ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [show ∀ u : {x : L // x ≠ 0},
          Fintype.card {v : L // v ∉ Submodule.span F ({u.1} : Set L)} =
            Nat.card F ^ 2 - Nat.card F from fun u ↦ by
          rw [Fintype.card_subtype_compl, hcardL, Module.card_eq_pow_finrank (K := F),
            finrank_span_singleton u.2, pow_one, Nat.card_eq_fintype_card],
        Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype_compl,
        show Fintype.card {x : L // x = 0} = 1 from Fintype.card_unique, hcardL]
    have hmul := Subgroup.index_mul_card (linearSingerNormalizer F L)
    rw [natCard_linearSingerNormalizer, hn] at hmul
    have hidx_le : (linearSingerNormalizer F L).index ≤ 3 := by
      rcases (by omega : Nat.card F = 2 ∨ Nat.card F = 3) with hq' | hq' <;>
        rw [hq'] at hGL_le hmul <;> omega
    have : Finite (L ≃ₗ[F] L) := finite_linearEquiv
    exact exists_two_conj_inf_le_normalCore_of_index_le_three hidx_le fun h0 ↦ by
      rw [h0, zero_mul] at hmul; exact absurd hmul.symm (Nat.ne_of_gt Nat.card_pos)
  · have hq4 : 4 ≤ Nat.card F := by omega
    obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Lˣ)
    have hθ_ord : orderOf θ = Nat.card F ^ 2 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_eq_fintype_card, Fintype.card_units,
        Module.card_eq_pow_finrank (K := F), hn, Nat.card_eq_fintype_card]
    have hq2_v (v : L) : v ^ (Nat.card F ^ 2) = v := by
      simpa [hn] using pow_card_pow_finrank (F := F) v
    have hqq (x : L) : (x ^ Nat.card F) ^ Nat.card F = x := by
      rw [← pow_mul, show Nat.card F * Nat.card F = Nat.card F ^ 2 by ring, hq2_v]
    have hpow_add (γ v : L) : (v + γ * v ^ Nat.card F) ^ Nat.card F =
        v ^ Nat.card F + γ ^ Nat.card F * v := by
      have := map_add (frobRingHom (F := F) 1) v (γ * v ^ Nat.card F)
      rwa [map_mul, frobRingHom_one_apply, frobRingHom_one_apply, frobRingHom_one_apply,
        frobRingHom_one_apply, hqq] at this
    have hmk (γ : Lˣ) (hγ : γ ^ (Nat.card F + 1) ≠ 1) :
        ∃ g : L ≃ₗ[F] L, ∀ v : L, g v = v + (γ : L) * v ^ Nat.card F := by
      have hden : 1 - (γ : L) ^ (Nat.card F + 1) ≠ 0 := sub_ne_zero.mpr fun h1 ↦
        hγ (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1.symm))
      let c : L := (1 - (γ : L) ^ (Nat.card F + 1))⁻¹
      have hc_fix : c ^ Nat.card F = c := by
        rw [inv_pow, ← frobRingHom_one_apply (F := F), map_sub, map_one, frobRingHom_one_apply,
          ← pow_mul, show (Nat.card F + 1) * Nat.card F = Nat.card F ^ 2 + Nat.card F by ring,
          pow_add, hq2_v, ← pow_succ']
      have hneg : (-(γ : L)) ^ Nat.card F = -((γ : L) ^ Nat.card F) := by
        simpa [frobRingHom_one_apply] using map_neg (frobRingHom (F := F) 1) (γ : L)
      refine ⟨{ toFun := fun v ↦ v + (γ : L) * v ^ Nat.card F
                invFun := fun w ↦ c * (w + (-(γ : L)) * w ^ Nat.card F)
                left_inv := fun v ↦ by
                  dsimp only; rw [hpow_add, show v + (γ : L) * v ^ Nat.card F + -(γ : L) *
                    (v ^ Nat.card F + (γ : L) ^ Nat.card F * v) = (1 - (γ : L) ^ (Nat.card F + 1)) *
                    v by rw [pow_succ']; ring, ← mul_assoc, inv_mul_cancel₀ hden, one_mul]
                right_inv := fun w ↦ by
                  dsimp only; rw [mul_pow, hc_fix, hpow_add, hneg, show c * (w + -(γ : L) *
                    w ^ Nat.card F) + (γ : L) * (c * (w ^ Nat.card F + -((γ : L) ^ Nat.card F) *
                    w)) = c * (1 - (γ : L) ^ (Nat.card F + 1)) * w by rw [pow_succ']; ring,
                    inv_mul_cancel₀ hden, one_mul]
                map_add' := fun u v ↦ by
                  rw [← frobeniusLinearEquiv_apply F L, map_add, frobeniusLinearEquiv_apply,
                    frobeniusLinearEquiv_apply, mul_add]; abel
                map_smul' := fun r v ↦ by
                  rw [RingHom.id_apply, ← frobeniusLinearEquiv_apply F L, map_smul,
                    frobeniusLinearEquiv_apply, smul_add, mul_smul_comm] }, fun _ ↦ rfl⟩
    have hq_sq : 2 * (Nat.card F + 1) + 1 < Nat.card F ^ 2 := by nlinarith
    have hord (m : ℕ) (hm0 : 0 < m) (hmlt : m < Nat.card F ^ 2 - 1) : θ ^ m ≠ 1 := fun h ↦
      absurd (Nat.le_of_dvd hm0 (hθ_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h)) (by omega)
    have hθ_ne : θ ^ (2 * (Nat.card F + 1)) ≠ 1 := hord _ (by omega) (by omega)
    obtain ⟨g₁, hg₁⟩ := hmk θ (fun h1 ↦ hθ_ne (by rw [mul_comm, pow_mul, h1, one_pow]))
    obtain ⟨g₂, hg₂⟩ := hmk (θ ^ 2) (by rwa [← pow_mul])
    refine ⟨g₁, g₂, le_trans ?_ (Subgroup.normal_le_normalCore.mpr
      ((scalarLinearEquivSubgroup_eq_center F L) ▸
        scalarLinearEquivSubgroup_le_linearSingerNormalizer F L))⟩
    show linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₂).toMonoidHom ≤
          Subgroup.center (L ≃ₗ[F] L)
    rintro h ⟨⟨hh, h₁, hh₁, hconj₁⟩, h₂, hh₂, hconj₂⟩; rw [← scalarLinearEquivSubgroup_eq_center]
    obtain ⟨a, j, hj, hh_v⟩ := mem_linearSingerNormalizer_iff.mp hh
    have hanal (γ : Lˣ) (g h' : L ≃ₗ[F] L) (hg : ∀ v : L, g v = v + (γ : L) * v ^ Nat.card F)
        (hh' : h' ∈ linearSingerNormalizer F L) (hconj : g * h' * g⁻¹ = h) :
        (j = 0 ∧ ((a : L) ^ Nat.card F = (a : L) ∨ (γ ^ (Nat.card F + 1)) ^ 2 = 1)) ∨
          (j = 1 ∧ (a ^ (Nat.card F - 1) = (γ ^ 2)⁻¹ ∨
            a ^ (Nat.card F - 1) = γ ^ (Nat.card F - 1))) := by
      have hcomm : h * g = g * h' := by rw [← hconj]; group
      obtain ⟨b, k, hk, hh'_v⟩ := mem_linearSingerNormalizer_iff.mp hh'
      have hv_eq (v : L) : (a : L) * (v + (γ : L) * v ^ Nat.card F) ^ (Nat.card F ^ j) =
          (b : L) * v ^ (Nat.card F ^ k) +
            (γ : L) * ((b : L) * v ^ (Nat.card F ^ k)) ^ Nat.card F := by
        have := DFunLike.congr_fun hcomm v; change h (g v) = g (h' v) at this
        rwa [hg, hg, hh_v, hh'_v] at this
      rcases (by omega : (j = 0 ∧ k = 0) ∨ (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨ (j = 1 ∧ k = 1))
        with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨h0, h1⟩ := frob2_eq_zero hn (c₀ := (a : L) - b)
          (c₁ := (a : L) * γ - γ * (b : L) ^ Nat.card F) fun v ↦ by
            have := hv_eq v; simp only [pow_zero, pow_one, mul_pow] at this; linear_combination this
        rw [← sub_eq_zero.mp h0] at h1
        exact Or.inl ⟨rfl, Or.inl (mul_left_cancel₀ γ.ne_zero (by linear_combination h1)).symm⟩
      · obtain ⟨h0, h1⟩ := frob2_eq_zero hn (c₀ := (a : L) - γ * (b : L) ^ Nat.card F)
          (c₁ := (a : L) * γ - b) fun v ↦ by
            have := hv_eq v; simp only [pow_zero, pow_one, mul_pow, hqq] at this
            linear_combination this
        have hr : (a : L) = (a : L) ^ Nat.card F * (γ : L) ^ (Nat.card F + 1) := by
          rw [← sub_eq_zero.mp h1, mul_pow] at h0; rw [pow_succ']; linear_combination h0
        have hrq := congrArg (frobRingHom (F := F) 1) hr
        rw [map_mul, frobRingHom_one_apply, frobRingHom_one_apply, frobRingHom_one_apply, hqq,
          ← pow_mul, show (Nat.card F + 1) * Nat.card F = Nat.card F ^ 2 + Nat.card F by ring,
          pow_add, hq2_v, ← pow_succ'] at hrq
        exact Or.inl ⟨rfl, Or.inr (Units.ext (by
          simpa [Units.val_pow_eq_pow_val] using mul_left_cancel₀
            (mul_ne_zero a.ne_zero (pow_ne_zero _ a.ne_zero))
            (by linear_combination -((a : L) * (γ : L) ^ (Nat.card F + 1)) * hr - (a : L) * hrq :
              (a : L) * (a : L) ^ Nat.card F * ((γ : L) ^ (Nat.card F + 1)) ^ 2 =
                (a : L) * (a : L) ^ Nat.card F * 1)))⟩
      · obtain ⟨h0, h1⟩ := frob2_eq_zero hn (c₀ := (a : L) * (γ : L) ^ Nat.card F - b)
          (c₁ := (a : L) - γ * (b : L) ^ Nat.card F) fun v ↦ by
            have := hv_eq v; simp only [pow_zero, pow_one, hpow_add, mul_pow] at this
            linear_combination this
        rw [← sub_eq_zero.mp h0, mul_pow, hqq] at h1
        have hu : a = a ^ Nat.card F * γ ^ 2 := Units.ext (by
          simpa [Units.val_pow_eq_pow_val] using
            (by linear_combination h1 : (a : L) = (a : L) ^ Nat.card F * (γ : L) ^ 2))
        exact Or.inr ⟨rfl, Or.inl (eq_inv_iff_mul_eq_one.mpr (mul_left_cancel (a := a)
          (by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one, ← hu])))⟩
      · obtain ⟨h0, h1⟩ := frob2_eq_zero hn
          (c₀ := (a : L) * (γ : L) ^ Nat.card F - γ * (b : L) ^ Nat.card F)
          (c₁ := (a : L) - b) fun v ↦ by
            have := hv_eq v; simp only [pow_one, hpow_add, mul_pow, hqq] at this
            linear_combination this
        rw [← sub_eq_zero.mp h1] at h0
        have hu : a * γ ^ Nat.card F = γ * a ^ Nat.card F :=
          Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h0)
        exact Or.inr ⟨rfl, Or.inr (mul_left_cancel (a := a * γ) (by
          rw [mul_comm a γ, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), ← hu,
            mul_comm γ a, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]))⟩
    rcases hanal θ g₁ h₁ hg₁ hh₁ hconj₁ with ⟨rfl, ha_fix | hbad⟩ | ⟨_, h1⟩
    · exact mem_scalar_of_pow_card_eq_self (by simpa using hh_v) ha_fix
    · exact absurd (by rwa [mul_comm, pow_mul]) hθ_ne
    · exfalso; rcases hanal (θ ^ 2) g₂ h₂ hg₂ hh₂ hconj₂ with ⟨hj0, _⟩ | ⟨_, h2⟩
      · omega
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · have h4 : θ ^ 4 = θ ^ 2 := by
            have := inv_injective (h1.symm.trans h2); rw [← pow_mul] at this; exact this.symm
          exact hord 2 (by omega) (by omega)
            (mul_left_cancel (a := θ ^ 2) (by rw [← pow_add, h4, mul_one]))
        · exact hord (2 * Nat.card F) (by omega) (by omega)
            (by rw [show 2 * Nat.card F = 2 + 2 * (Nat.card F - 1) by omega, pow_add, pow_mul,
              ← h1.symm.trans h2, mul_inv_cancel])
        · exact hord (Nat.card F + 3) (by omega) (by omega)
            (by rw [show Nat.card F + 3 = (Nat.card F - 1) + 4 by omega, pow_add, h1.symm.trans h2,
              ← pow_mul, show 2 * 2 = 4 by rfl, inv_mul_cancel])
        · have heq := h1.symm.trans h2
          rw [← pow_mul, show 2 * (Nat.card F - 1) = (Nat.card F - 1) + (Nat.card F - 1) by omega,
            pow_add] at heq
          exact hord (Nat.card F - 1) (by omega) (by omega)
            (mul_left_cancel (a := θ ^ (Nat.card F - 1)) (by rw [← heq, mul_one]))

/-- Unified two-conjugate intersection theorem: for every finite field extension $L / F$, there
exist $g_1, g_2 \in (L \simeq_F L)$ such that
$H \cap H^{g_1} \cap H^{g_2} \le \mathrm{Core}_{\mathrm{GL}_F(L)}(H)$ where
$H = \mathrm{Sin}(L/F) \rtimes \langle \varphi \rangle$. -/
theorem exists_two_conj_inf_linearSingerNormalizer_le_normalCore :
    ∃ g₁ g₂ : L ≃ₗ[F] L,
      linearSingerNormalizer F L ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizer F L).map (MulAut.conj g₂).toMonoidHom ≤
          (linearSingerNormalizer F L).normalCore := by
  have hcl : Subgroup.center (L ≃ₗ[F] L) ≤ (linearSingerNormalizer F L).normalCore :=
    Subgroup.normal_le_normalCore.mpr ((scalarLinearEquivSubgroup_eq_center F L) ▸
      scalarLinearEquivSubgroup_le_linearSingerNormalizer F L)
  have hn_pos : 0 < Module.finrank F L := Module.finrank_pos
  by_cases hn5 : 5 ≤ Module.finrank F L
  · obtain ⟨g, hg⟩ := exists_conj_inf_linearSingerNormalizer_eq_center_of_five_le F L hn5
    exact ⟨g, 1, (inf_le_left.trans hg.le).trans hcl⟩
  · rcases (by omega : Module.finrank F L = 1 ∨ Module.finrank F L = 2 ∨
        Module.finrank F L = 3 ∨ Module.finrank F L = 4) with hn1 | hn2 | hn3 | hn4
    · refine ⟨1, 1, ?_⟩
      rw [show linearSingerNormalizer F L = ⊤ from eq_top_iff.mpr fun g _ ↦
        mem_linearSingerNormalizer_iff.mpr ⟨Units.mk0 (g 1)
          ((map_ne_zero_iff g g.injective).mpr one_ne_zero), 0, by omega, fun v ↦ by
            obtain ⟨c, hc⟩ := (pow_card_eq_self_iff_mem_range_algebraMap (F := F) v).mp
              (by simpa [hn1] using pow_card_pow_finrank (F := F) v)
            rw [← hc, pow_zero, pow_one, Algebra.algebraMap_eq_smul_one, map_smul,
              Algebra.smul_def, Algebra.smul_def, mul_one, Units.val_mk0, mul_comm]⟩]
      simp [Subgroup.normalCore_eq_self]
    · exact exists_two_conj_inf_linearSingerNormalizer_le_normalCore_of_eq_two F L hn2
    · obtain ⟨g₁, g₂, hg⟩ :=
        exists_two_conj_inf_linearSingerNormalizer_eq_center_of_eq_three F L hn3
      exact ⟨g₁, g₂, hg.le.trans hcl⟩
    · obtain ⟨g₁, g₂, hg⟩ :=
        exists_two_conj_inf_linearSingerNormalizer_eq_center_of_eq_four F L hn4
      exact ⟨g₁, g₂, hg.le.trans hcl⟩

variable {F L}

private lemma map_conj_linearSingerNormalizerMatrix {n : ℕ} (b : Module.Basis (Fin n) F L)
    (g₀ : L ≃ₗ[F] L) :
    (linearSingerNormalizerMatrix b).map (MulAut.conj (linearEquivToGL b g₀)).toMonoidHom =
      ((linearSingerNormalizer F L).map (MulAut.conj g₀).toMonoidHom).map
        (linearEquivToGL b).toMonoidHom := by
  ext M; simp only [linearSingerNormalizerMatrix_def, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hM⟩ ↦ ⟨g₀ * h * g₀⁻¹, ⟨h, hh, rfl⟩, by simpa using hM⟩,
    fun ⟨_, ⟨h, hh, rfl⟩, hM⟩ ↦ ⟨linearEquivToGL b h, ⟨h, hh, rfl⟩, by simpa using hM⟩⟩

/-- Basis transport of `SingerCycle.exists_conj_inf_linearSingerNormalizer_eq_center_of_five_le`
to $\mathrm{GL}_n(F)$ for $n \ge 5$. -/
theorem exists_conj_inf_linearSingerNormalizerMatrix_eq_center_of_five_le {n : ℕ}
    (b : Module.Basis (Fin n) F L) (hn : 5 ≤ n) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F,
      linearSingerNormalizerMatrix b ⊓
        (linearSingerNormalizerMatrix b).map (MulAut.conj g).toMonoidHom =
          Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) := by
  obtain ⟨g₀, hg₀⟩ := exists_conj_inf_linearSingerNormalizer_eq_center_of_five_le F L
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact hn)
  refine ⟨linearEquivToGL b g₀, ?_⟩
  rw [map_conj_linearSingerNormalizerMatrix, linearSingerNormalizerMatrix_def,
    ← Subgroup.map_inf _ _ _ (linearEquivToGL b).injective, hg₀,
    ← scalarLinearEquivSubgroup_eq_center, map_scalarLinearEquivSubgroup_eq_scalarGLSubgroup,
    scalarGLSubgroup_eq_center]

/-- Basis transport of `SingerCycle.exists_two_conj_inf_linearSingerNormalizer_le_normalCore`
to $\mathrm{GL}_n(F)$ for all $n \ge 1$. -/
theorem exists_two_conj_inf_linearSingerNormalizerMatrix_le_normalCore {n : ℕ}
    (b : Module.Basis (Fin n) F L) :
    ∃ g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) F,
      linearSingerNormalizerMatrix b ⊓
        (linearSingerNormalizerMatrix b).map (MulAut.conj g₁).toMonoidHom ⊓
        (linearSingerNormalizerMatrix b).map (MulAut.conj g₂).toMonoidHom ≤
          (linearSingerNormalizerMatrix b).normalCore := by
  obtain ⟨g₁, g₂, hg⟩ := exists_two_conj_inf_linearSingerNormalizer_le_normalCore F L
  refine ⟨linearEquivToGL b g₁, linearEquivToGL b g₂, ?_⟩
  rw [map_conj_linearSingerNormalizerMatrix, map_conj_linearSingerNormalizerMatrix,
    linearSingerNormalizerMatrix_def, ← Subgroup.map_inf _ _ _ (linearEquivToGL b).injective,
    ← Subgroup.map_inf _ _ _ (linearEquivToGL b).injective]
  have : ((linearSingerNormalizer F L).normalCore.map (linearEquivToGL b).toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance (linearEquivToGL b).toMonoidHom (linearEquivToGL b).surjective
  exact (Subgroup.map_mono hg).trans (Subgroup.normal_le_normalCore.mpr
    (Subgroup.map_mono (linearSingerNormalizer F L).normalCore_le))

end BaseSizeDegreeTwoAndUnified

end SingerCycle
