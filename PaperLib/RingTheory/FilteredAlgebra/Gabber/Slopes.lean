module

public import PaperLib.RingTheory.FilteredAlgebra.Gabber.Weighted
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Gabber's Critical Slope Analysis for Weighted Filtrations

This module implements the slope-set and localization foundation (Sections II–III of Gabber 1981)
for the weighted filtrations in `PaperLib.RingTheory.FilteredAlgebra.Gabber.Weighted`.

Given a `LocalDeformation` package `L` (a completed local deformation `Â`, residue field `κ` of
char 0, finitely generated `s`-torsion-free module `M̂` with `length(M̂ / ŝ M̂) = ℓ ≥ 1`, and a
non-vanishing commutator witness `[a, b] = s c`), we define the open downward-closed slope set
`E L ⊆ ℝ`, establish `2 ∈ E L` via a trace calculation on the `(2, 1)`-graded module over
`K = Frac(κ[T])`, prove `ℓ ∉ E L`, prove minimal primes of homogeneous ideals in `GrRing p q`
(`2q < p`) are homogeneous, and prove `length_{B_𝔪}(W_𝔪) * dim_K(B/𝔪) ≤ dim_K W`.

## References

- O. Gabber, *The integrability of the characteristic variety*, *Amer. J. Math.* **103** (1981),
  no. 3, 445–468, Theorem I & Section II–III; DOI `10.2307/2374101`.
-/

public section

namespace PaperLib.Gabber

namespace LocalDeformation

universe u

variable (L : LocalDeformation.{u})

/-! ### 1. The Slope Set `E L` and Its Basic Properties -/

/-- The slope set `E L ⊆ ℝ`: positive real numbers `α` for which some power `s^k` (`k ≥ 1`)
maps `M` into the strict weighted filtration `∑_{k α < i + j α} I_1^i s^j M`. -/
def E : Set ℝ :=
  { α | 0 < α ∧ ∃ k : ℕ, 0 < k ∧
    L.sPowSubmodule k ≤
      ⨆ (i : ℕ) (j : ℕ) (_ : (k : ℝ) * α < (i : ℝ) + (j : ℝ) * α),
        (L.I1Pow i * L.sIdeal j) • (⊤ : Submodule L.R L.M) }

/-- Characterization of rational membership `(p : ℝ) / q ∈ E L` via `GM p q (p * k + 1)`. -/
theorem rat_mem_E_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((p : ℝ) / q) ∈ L.E ↔
      ∃ k : ℕ, 0 < k ∧ L.sPowSubmodule k ≤ L.GM p q ((p * k + 1 : ℕ) : ℤ) := by
  have hpos : (0 : ℝ) < (p : ℝ) / q := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hiSup : ∀ k : ℕ,
      (⨆ (i : ℕ) (j : ℕ)
          (_ : (k : ℝ) * ((p : ℝ) / q) < (i : ℝ) + (j : ℝ) * ((p : ℝ) / q)),
        (L.I1Pow i * L.sIdeal j) • (⊤ : Submodule L.R L.M)) =
      L.GM p q ((p * k + 1 : ℕ) : ℤ) := by
    intro k
    have hiff : ∀ i j : ℕ,
        ((k : ℝ) * ((p : ℝ) / q) < (i : ℝ) + (j : ℝ) * ((p : ℝ) / q)) ↔
          (((p * k + 1 : ℕ) : ℤ) ≤ (q : ℤ) * i + (p : ℤ) * j) := by
      intro i j
      have h1 : ((k : ℝ) * ((p : ℝ) / q) < (i : ℝ) + (j : ℝ) * ((p : ℝ) / q)) ↔
          ((p * k : ℕ) : ℝ) < ((q * i + p * j : ℕ) : ℝ) := by
        push_cast
        constructor <;> intro h
        · have := mul_lt_mul_of_pos_right h hqpos
          field_simp [hqpos.ne'] at this; linarith
        · rw [← mul_lt_mul_iff_left₀ hqpos]; field_simp [hqpos.ne']; linarith
      rw [h1, Nat.cast_lt]
      constructor <;> intro h <;> omega
    have hnot : ¬ (((p * k + 1 : ℕ) : ℤ) ≤ 0) := by
      have : (0 : ℤ) ≤ ((p * k : ℕ) : ℤ) := Nat.cast_nonneg _
      push_cast at this ⊢; linarith
    rw [L.GM_def, L.G_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    simp only [Submodule.iSup_smul]
    refine iSup_congr fun i ↦ iSup_congr fun j ↦ ?_
    exact iSup_congr_Prop (hiff i j) fun _ ↦ rfl
  simp only [E, Set.mem_ofPred_eq, hpos, true_and]
  exact ⟨fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, hiSup k ▸ hle⟩,
    fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, (hiSup k).symm ▸ hle⟩⟩

/-- Centrality of `s^k` shifts `sPowSubmodule k ≤ GM p q (p * k + 1)` to any degree `n`. -/
theorem s_pow_smul_mem_GM_of_le {p q k : ℕ}
    (h : L.sPowSubmodule k ≤ L.GM p q ((p * k + 1 : ℕ) : ℤ))
    {n : ℤ} {m : L.M} (hm : m ∈ L.GM p q n) :
    L.s ^ k • m ∈ L.GM p q (n + (p * k + 1 : ℕ)) := by
  refine Submodule.smul_induction_on
    (p := fun w ↦ L.s ^ k • w ∈ L.GM p q (n + (p * k + 1 : ℕ)))
    hm ?_ (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂)
  intro r hr w _
  have hcomm : L.s ^ k • (r • w) = r • (L.s ^ k • w) := by
    rw [smul_smul, L.s_pow_central k r, ← smul_smul]
  rw [hcomm]
  have hsw : L.s ^ k • w ∈ L.GM p q ((p * k + 1 : ℕ) : ℤ) := h ⟨w, rfl⟩
  exact L.smul_mem_GM p q hr hsw

/-- `L.sPowSubmodule k ≤ L.GM p q (p * k + 1)` iff `(L.grS p q) ^ k` annihilates `GrMod p q`. -/
theorem sPowSubmodule_le_GM_iff_grS_pow_smul_eq_zero (p q k : ℕ) :
    L.sPowSubmodule k ≤ L.GM p q ((p * k + 1 : ℕ) : ℤ) ↔
      ∀ z : L.GrMod p q, L.grS p q ^ k • z = 0 := by
  constructor
  · intro h z
    induction z using DirectSum.induction_on with
    | zero => exact smul_zero _
    | add z₁ z₂ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
    | of n x =>
      obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [L.grS_pow, L.grMod_of_smul_of]
      change DirectSum.of _ (p * k + n)
        (L.grMSmul p q (p * k) n (L.mkGrR p q (p * k) _) (L.mkGrM p q n ⟨m, hm⟩)) = 0
      rw [L.grMSmul_mk]
      have hsm : L.s ^ k • m ∈ L.GM p q ((p * k + n : ℕ) : ℤ) := by
        have := L.smul_mem_GM p q (L.s_pow_mem_G p q k) hm
        simpa [Nat.cast_add] using this
      have h0 : L.mkGrM p q (p * k + n) ⟨L.s ^ k • m, hsm⟩ = 0 := by
        rw [L.mkGrM_eq_zero_iff]
        have hmem := L.s_pow_smul_mem_GM_of_le h hm
        exact L.GM_antitone p q (by push_cast; omega) hmem
      rw [h0, map_zero]
  · intro hz w hw
    obtain ⟨m, rfl⟩ := hw
    have hm0 : m ∈ L.GM p q 0 := by rw [L.GM_of_nonpos p q le_rfl]; trivial
    have h0 := hz (DirectSum.of (L.GrM p q) 0 (L.mkGrM p q 0 ⟨m, hm0⟩))
    rw [L.grS_pow, L.grMod_of_smul_of, L.grMSmul_mk] at h0
    have hsm : L.s ^ k • m ∈ L.GM p q ((p * k + 0 : ℕ) : ℤ) := by
      simpa [Nat.cast_add] using L.smul_mem_GM p q (L.s_pow_mem_G p q k) hm0
    have h1 : L.mkGrM p q (p * k + 0) ⟨L.s ^ k • m, hsm⟩ = 0 := by
      have := congrArg (fun z : L.GrMod p q ↦ z (p * k + 0)) h0
      simpa [DirectSum.of_eq_same] using this
    rw [L.mkGrM_eq_zero_iff] at h1
    simpa [Nat.cast_add, add_zero] using h1

/-- `E L` is downward-closed on `(0, ∞)`. -/
theorem E_downward_closed {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hα : α ∈ L.E) :
    β ∈ L.E := by
  rcases hα with ⟨_, k, hk, hle⟩
  refine ⟨hβ, k, hk, hle.trans (iSup₂_mono fun i j ↦ iSup_le fun hij ↦ ?_)⟩
  have hβij : (k : ℝ) * β < (i : ℝ) + (j : ℝ) * β := by
    by_cases hjk : j ≤ k
    · have hkj : (0 : ℝ) ≤ (k : ℝ) - j := by
        have : (j : ℝ) ≤ k := by exact_mod_cast hjk
        linarith
      have h1 : ((k : ℝ) - j) * β ≤ ((k : ℝ) - j) * α :=
        mul_le_mul_of_nonneg_left hβα hkj
      linarith
    · have hkj : (0 : ℝ) < (j : ℝ) - k := by
        have : k < j := Nat.lt_of_not_le hjk
        have : (k : ℝ) < j := by exact_mod_cast this
        linarith
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1 : (0 : ℝ) < ((j : ℝ) - k) * β := mul_pos hkj hβ
      linarith
  exact le_iSup_of_le hβij le_rfl

/-- `E L` is open on the right. -/
theorem E_open_right {α : ℝ} (hα : α ∈ L.E) :
    ∃ δ > 0, ∀ β : ℝ, α ≤ β → β < α + δ → β ∈ L.E := by
  rcases hα with ⟨hαpos, k, hk, hle⟩
  let f : ℕ → ℝ := fun j ↦
    ((⌊((k - j : ℕ) : ℝ) * α⌋ + 1 : ℤ) : ℝ) / ((k - j : ℕ) : ℝ) - α
  have hf_pos : ∀ j ∈ Finset.range k, 0 < f j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjk
    dsimp only [f]
    rw [sub_pos, lt_div_iff₀ hkj_pos, mul_comm]
    push_cast
    exact Int.lt_floor_add_one _
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  refine ⟨(Finset.range k).inf' hne f, (Finset.lt_inf'_iff hne).mpr hf_pos, ?_⟩
  intro β hαβ hβδ
  refine ⟨lt_of_lt_of_le hαpos hαβ, k, hk,
    hle.trans (iSup₂_mono fun i j ↦ iSup_le fun hij ↦ ?_)⟩
  have hβij : (k : ℝ) * β < (i : ℝ) + (j : ℝ) * β := by
    by_cases hjk : j < k
    · have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjk
      have hkj_eq : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := by exact_mod_cast Nat.cast_sub hjk.le
      have h1 : ((k - j : ℕ) : ℝ) * α < (i : ℝ) := by rw [hkj_eq]; linarith
      have hfl : ⌊((k - j : ℕ) : ℝ) * α⌋ + 1 ≤ (i : ℤ) := by
        have : ⌊((k - j : ℕ) : ℝ) * α⌋ < (i : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast h1)
        omega
      have hflR : ((⌊((k - j : ℕ) : ℝ) * α⌋ + 1 : ℤ) : ℝ) ≤ (i : ℝ) := by
        exact_mod_cast hfl
      have hδle : (Finset.range k).inf' hne f ≤ f j :=
        Finset.inf'_le f (Finset.mem_range.mpr hjk)
      have hβlt :
          β < ((⌊((k - j : ℕ) : ℝ) * α⌋ + 1 : ℤ) : ℝ) / ((k - j : ℕ) : ℝ) := by
        dsimp only [f] at hδle; linarith
      have hmul := (lt_div_iff₀ hkj_pos).mp hβlt
      rw [hkj_eq] at hmul hflR; linarith
    · have hkj : k ≤ j := Nat.le_of_not_lt hjk
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · have : (0 : ℝ) < i := by linarith
        linarith
      · have hjk_pos : (0 : ℝ) < (j : ℝ) - k := by
          have : (k : ℝ) < j := by exact_mod_cast hlt
          linarith
        have hβpos : 0 < β := lt_of_lt_of_le hαpos hαβ
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have := mul_pos hjk_pos hβpos
        linarith
  exact le_iSup_of_le hβij le_rfl

/-- `L.s ^ k` is regular on `L.M`. -/
theorem s_pow_reg_M (k : ℕ) {m : L.M} (hm : L.s ^ k • m = 0) : m = 0 := by
  induction k generalizing m with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ', mul_smul] at hm
    exact ih (L.s_reg_M _ hm)

/-- For `n ≥ 1`, every element of `I1Pow n` is a finite sum of `n`-fold products from `I_1`. -/
private theorem mem_I1Pow_closure_prod {n : ℕ} (hn : 1 ≤ n) {x : L.R} (hx : x ∈ L.I1Pow n) :
    x ∈ AddSubmonoid.closure { r : L.R | ∃ f : Fin n → L.R,
      (∀ i, L.ρ (f i) = 0) ∧ r = (List.ofFn f).prod } := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [L.I1Pow_one] at hx
      exact AddSubmonoid.subset_closure ⟨fun _ ↦ x, fun _ ↦ L.mem_I1_iff.mp hx, by simp⟩
    | succ m =>
      rw [L.I1Pow_succ] at hx
      refine Submodule.mul_induction_on
        (C := fun w ↦ w ∈ AddSubmonoid.closure { r : L.R | ∃ f : Fin (m + 2) → L.R,
          (∀ i, L.ρ (f i) = 0) ∧ r = (List.ofFn f).prod }) hx ?_
        (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      intro a ha b hb
      have ha' := ih (by omega) ha
      refine AddSubmonoid.closure_induction (motive := fun a _ ↦
        a * b ∈ AddSubmonoid.closure { r : L.R | ∃ f : Fin (m + 2) → L.R,
          (∀ i, L.ρ (f i) = 0) ∧ r = (List.ofFn f).prod }) ?_ ?_ ?_ ha'
      · rintro _ ⟨f, hf, rfl⟩
        refine AddSubmonoid.subset_closure ⟨Fin.snoc f b, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [Fin.snoc_last] using L.mem_I1_iff.mp hb
          · simpa [Fin.snoc_castSucc] using hf j
        · conv_rhs => rw [List.ofFn_succ', Fin.snoc_last, List.prod_concat]
          congr 1
          exact congrArg List.prod
            (congrArg List.ofFn (funext fun j ↦ by simp [Fin.snoc_castSucc]))
      · simp
      · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv

/-- `L.I1Pow L.ℓ • ⊤ ≤ L.sPowSubmodule 1`. -/
theorem I1Pow_ell_smul_le : L.I1Pow L.ℓ • (⊤ : Submodule L.R L.M) ≤ L.sPowSubmodule 1 := by
  intro w hw
  refine Submodule.smul_induction_on (p := fun w ↦ w ∈ L.sPowSubmodule 1) hw ?_
    (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
  intro r hr m _
  have hcl := L.mem_I1Pow_closure_prod L.ℓ_pos hr
  refine AddSubmonoid.closure_induction (motive := fun r _ ↦ r • m ∈ L.sPowSubmodule 1)
    ?_ ?_ ?_ hcl
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨m', hm'⟩ := L.I1_pow_smul f hf m
    exact ⟨m', by rw [pow_one, ← hm']⟩
  · simp
  · intro u v _ _ hu hv; rw [add_smul]; exact add_mem hu hv

/-- For every `t : ℕ`, `L.I1Pow (L.ℓ * t) • ⊤ ≤ L.sPowSubmodule t`. -/
theorem I1Pow_mul_ell_smul_le (t : ℕ) :
    L.I1Pow (L.ℓ * t) • (⊤ : Submodule L.R L.M) ≤ L.sPowSubmodule t := by
  induction t with
  | zero =>
    intro w _; exact ⟨w, by simp⟩
  | succ t ih =>
    intro w hw
    have hmul : L.ℓ * (t + 1) = L.ℓ * t + L.ℓ := by ring
    rw [hmul, ← L.I1Pow_mul_I1Pow, Submodule.mul_smul] at hw
    refine Submodule.smul_induction_on (p := fun w ↦ w ∈ L.sPowSubmodule (t + 1)) hw ?_
      (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    intro r hr x hx
    obtain ⟨y, hy⟩ := L.I1Pow_ell_smul_le hx
    have hry : r • y ∈ L.sPowSubmodule t := ih (Submodule.smul_mem_smul hr trivial)
    obtain ⟨z, hz⟩ := hry
    refine ⟨z, ?_⟩
    rw [hy, pow_one, smul_smul, ← L.s_central r, ← smul_smul, hz, pow_succ', mul_smul]

/-- `L.ℓ` does not belong to `E L`. -/
theorem ell_notMem_E : (L.ℓ : ℝ) ∉ L.E := by
  intro hmem
  have hmem' : ((L.ℓ : ℝ) / (1 : ℕ)) ∈ L.E := by simpa using hmem
  obtain ⟨k, _, hle⟩ := (L.rat_mem_E_iff L.ℓ_pos le_rfl).mp hmem'
  let skI1M : Submodule L.R L.M :=
    { carrier := { w | ∃ x ∈ L.I1 • (⊤ : Submodule L.R L.M), w = L.s ^ k • x }
      zero_mem' := ⟨0, zero_mem _, (smul_zero _).symm⟩
      add_mem' := fun ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
        ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [h₁, h₂, smul_add]⟩
      smul_mem' := fun r _ ⟨x, hx, h⟩ ↦
        ⟨r • x, Submodule.smul_mem _ r hx, by
          rw [h, smul_smul, ← L.s_pow_central k r, ← smul_smul]⟩ }
  have hGM_le : L.GM L.ℓ 1 ((L.ℓ * k + 1 : ℕ) : ℤ) ≤ skI1M := by
    intro w hw
    refine Submodule.smul_induction_on (p := fun w ↦ w ∈ skI1M) hw ?_
      (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    intro r hr m _
    have hpos_lk : (0 : ℤ) < ((L.ℓ * k + 1 : ℕ) : ℤ) := by
      have : (0 : ℤ) ≤ ((L.ℓ * k : ℕ) : ℤ) := Nat.cast_nonneg _
      push_cast at this ⊢; linarith
    refine L.G_induction L.ℓ 1 (P := fun r ↦ r • m ∈ skI1M) hr hpos_lk ?_
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
    intro i j hij x hx
    refine Submodule.mul_induction_on (C := fun x ↦ x • m ∈ skI1M) hx ?_
      (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
    intro a ha b hb
    rcases hb with ⟨y, rfl⟩
    by_cases hjk : k + 1 ≤ j
    · have hs1 : L.s ^ (j - k) ∈ L.I1 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j - k by omega)
        rw [ht, pow_succ, L.mem_I1_iff, map_mul, L.ρ_s, mul_zero]
      refine ⟨(a * y * L.s ^ (j - k)) • m, ?_, ?_⟩
      · rw [mul_smul]
        exact Submodule.smul_mem _ (a * y) (Submodule.smul_mem_smul hs1 trivial)
      · rw [← mul_smul]; congr 1
        rw [L.s_pow_central k, mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    · have hkj : j ≤ k := by omega
      have hi : 1 + L.ℓ * (k - j) ≤ i := by
        have : (L.ℓ * k + 1 : ℤ) ≤ i + L.ℓ * j := by simpa using hij
        have h1 : (1 : ℤ) + (L.ℓ : ℤ) * ((k - j : ℕ) : ℤ) ≤ i := by
          rw [Nat.cast_sub hkj]; nlinarith
        exact_mod_cast h1
      have ha' : a ∈ L.I1 * L.I1Pow (L.ℓ * (k - j)) := by
        rw [← L.I1Pow_one, L.I1Pow_mul_I1Pow]
        exact L.I1Pow_antitone hi ha
      have hsm : (a * (y * L.s ^ j)) • m = L.s ^ j • (a • (y • m)) := by
        rw [← mul_smul, ← mul_smul]; congr 1
        rw [← L.s_pow_central j y, ← mul_assoc, ← L.s_pow_central j a, mul_assoc]
      rw [hsm]
      refine Submodule.mul_induction_on
        (C := fun a ↦ L.s ^ j • (a • (y • m)) ∈ skI1M) ha' ?_
        (fun _ _ h₁ h₂ ↦ by rw [add_smul, smul_add]; exact add_mem h₁ h₂)
      intro u hu v hv
      obtain ⟨z, hz⟩ := L.I1Pow_mul_ell_smul_le (k - j) (Submodule.smul_mem_smul hv trivial)
      refine ⟨u • z, Submodule.smul_mem_smul hu trivial, ?_⟩
      rw [mul_smul, hz, ← mul_smul, ← mul_smul, ← mul_smul]; congr 1
      rw [mul_assoc, ← L.s_pow_central (k - j) u, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hkj]
  have htop_I1 : (⊤ : Submodule L.R L.M) ≤ L.I1 • (⊤ : Submodule L.R L.M) := by
    intro m _
    obtain ⟨x, hx, hmx⟩ := hGM_le (hle ⟨m, rfl⟩)
    have heq : L.s ^ k • (m - x) = 0 := by rw [smul_sub, hmx, sub_self]
    have hm_eq : m = x := sub_eq_zero.mp (L.s_pow_reg_M k heq)
    exact hm_eq ▸ hx
  have htop_pow :
      ∀ t : ℕ, (⊤ : Submodule L.R L.M) ≤ L.I1Pow t • (⊤ : Submodule L.R L.M) := by
    intro t; induction t with
    | zero =>
      rw [L.I1Pow_zero]
      exact fun m _ ↦ by
        rw [← one_smul L.R m]
        exact Submodule.smul_mem_smul (show (1 : L.R) ∈ (⊤ : Submodule L.R L.R) by trivial)
          (show m ∈ (⊤ : Submodule L.R L.M) by trivial)
    | succ t ih =>
      rw [L.I1Pow_succ, Submodule.mul_smul]
      exact ih.trans (Submodule.smul_mono le_rfl htop_I1)
  have htop_s : (⊤ : Submodule L.R L.M) ≤ centralSmulSubmodule L.R L.s L.s_central L.M := by
    refine (htop_pow L.ℓ).trans (L.I1Pow_ell_smul_le.trans ?_)
    intro w ⟨m, hm⟩; exact ⟨m, by rw [hm, pow_one]⟩
  have hsub : Subsingleton (L.M ⧸ centralSmulSubmodule L.R L.s L.s_central L.M) := by
    refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr htop_s)
  have hlen0 : Module.length L.R (L.M ⧸ centralSmulSubmodule L.R L.s L.s_central L.M) = 0 :=
    Module.length_eq_zero_iff.mpr hsub
  rw [L.length_quot_s] at hlen0
  have hℓ0 : L.ℓ = 0 := Nat.cast_eq_zero.mp hlen0
  have := L.ℓ_pos; omega

/-! ### 2. Central `κ[T]`-Action, Localization `W_K`, Grading Torsion, and `dim_K W_K ≤ ℓ` -/

/-- Helper for heterogeneous equality in `GrR p q`. -/
private theorem mkGrR_heq' (p q : ℕ) {n m : ℕ} (h : n = m) (x : L.G p q n) (y : L.G p q m)
    (hxy : x.1 = y.1) : HEq (L.mkGrR p q n x) (L.mkGrR p q m y) := by
  subst h; rw [heq_eq_eq]; exact congrArg (L.mkGrR p q n) (Subtype.ext hxy)

/-- `L.grS p q` lies in the center of `L.GrRing p q`. -/
theorem grS_comm (p q : ℕ) (x : L.GrRing p q) : L.grS p q * x = x * L.grS p q := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add x₁ x₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
  | of j y =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [L.grS_def, L.grRing_of_mul_of, L.grRing_of_mul_of]
    change DirectSum.of _ (p + j) (L.grRMul p q p j (L.mkGrR p q p _) (L.mkGrR p q j v)) =
      DirectSum.of _ (j + p) (L.grRMul p q j p (L.mkGrR p q j v) (L.mkGrR p q p _))
    rw [L.grRMul_mk, L.grRMul_mk]
    have hdeg : p + j = j + p := add_comm p j
    exact DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.ext hdeg (L.mkGrR_heq' p q hdeg _ _ (L.s_central v.1)))

/-- Canonical ring homomorphism `κ[T] →+* GrRing p q` sending `T ↦ grS p q`. -/
noncomputable def polyToGrRing (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) :
    Polynomial L.κ →+* L.GrRing p q :=
  let _ : Algebra L.κ (L.GrRing p q) := L.algebraKappaGrRing hq hqp
  (Polynomial.aeval (L.grS p q)).toRingHom

/-- `polyToGrRing p q hq hqp` sends `C c` to `kappaToGrRing hq c`. -/
@[simp] theorem polyToGrRing_C (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) (c : L.κ) :
    L.polyToGrRing p q hq hqp (Polynomial.C c) = L.kappaToGrRing hq c := by
  dsimp only [polyToGrRing]
  let _ : Algebra L.κ (L.GrRing p q) := L.algebraKappaGrRing hq hqp
  exact Polynomial.aeval_C (L.grS p q) c

/-- `polyToGrRing p q hq hqp` sends `X` to `grS p q`. -/
@[simp] theorem polyToGrRing_X (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) :
    L.polyToGrRing p q hq hqp Polynomial.X = L.grS p q := by
  let _ : Algebra L.κ (L.GrRing p q) := L.algebraKappaGrRing hq hqp
  exact Polynomial.aeval_X (L.grS p q)

/-- `polyToGrRing p q hq hqp` sends `monomial i c` to `kappaToGrRing hq c * grS p q ^ i`. -/
@[simp] theorem polyToGrRing_monomial (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) (i : ℕ) (c : L.κ) :
    L.polyToGrRing p q hq hqp (Polynomial.monomial i c) = L.kappaToGrRing hq c * L.grS p q ^ i := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, L.polyToGrRing_C, L.polyToGrRing_X]

/-- When `1 ≤ q < p`, the image of `polyToGrRing` is central in `GrRing p q`. -/
theorem polyToGrRing_comm (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) (P : Polynomial L.κ)
    (x : L.GrRing p q) : L.polyToGrRing p q hq hqp P * x = x * L.polyToGrRing p q hq hqp P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, add_mul, mul_add, ih₁, ih₂]
  | monomial i c =>
    rw [L.polyToGrRing_monomial, mul_assoc]
    have hspow : L.grS p q ^ i * x = x * L.grS p q ^ i := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, mul_assoc, L.grS_comm, ← mul_assoc, ih, mul_assoc]
    rw [hspow, ← mul_assoc, L.kappaToGrRing_comm hq hqp, mul_assoc]

/-- `Polynomial L.κ`-module structure on `GrMod p q` via `polyToGrRing`. -/
@[expose, instance_reducible]
noncomputable def polyModGrMod (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) :
    Module (Polynomial L.κ) (L.GrMod p q) :=
  Module.compHom (L.GrMod p q) (L.polyToGrRing p q hq hqp)

/-- Helper: homogeneous degree of `(kappaToGrRing c * grS^i) • DirectSum.of _ k y`. -/
private theorem monomial_smul_of (p q : ℕ) (hq : 1 ≤ q) (i k : ℕ) (c : L.κ)
    (y : L.GrM p q k) :
    ∃ w : L.GrM p q (p * i + k),
      (L.kappaToGrRing hq c * L.grS p q ^ i) • DirectSum.of (L.GrM p q) k y =
        DirectSum.of (L.GrM p q) (p * i + k) w := by
  rw [← (L.ρ_surj c).choose_spec, L.kappaToGrRing_rho hq, mul_smul, L.grS_pow,
    L.grMod_of_smul_of, L.grMod_of_smul_of]
  have hof : ∀ {a b : ℕ} (h : a = b) (x : L.GrM p q a),
      DirectSum.of (L.GrM p q) a x = DirectSum.of (L.GrM p q) b (h ▸ x) := by
    rintro a _ rfl x; rfl
  exact ⟨_, hof (zero_add (p * i + k)) _⟩

/-- Evaluating a finite sum of `DFinsupp` functions at a coordinate. -/
private lemma dfinsupp_sum_apply {ι : Type*} {β : ℕ → Type*} [∀ i, AddCommMonoid (β i)]
    (s : Finset ι) (f : ι → Π₀ i, β i) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, (f i) n :=
  map_sum (DFinsupp.evalAddMonoidHom n) f s

/-- Support of `grS^d • z` is contained in `z.support.image (p * d + ·)`. -/
private theorem support_grS_pow_smul_subset (p q d : ℕ) [∀ i, DecidableEq (L.GrM p q i)]
    (z : L.GrMod p q) :
    (L.grS p q ^ d • z).support ⊆ z.support.image (p * d + ·) := by
  intro n hn
  have hne : (L.grS p q ^ d • z) n ≠ 0 := DFinsupp.mem_support_iff.mp hn
  have hsum : L.grS p q ^ d • z =
      ∑ k ∈ z.support, L.grS p q ^ d • DirectSum.of (L.GrM p q) k (z k) := by
    conv_lhs => rw [← DirectSum.sum_support_of z]
    rw [Finset.smul_sum]
  rw [hsum, dfinsupp_sum_apply] at hne
  obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [L.grS_pow, L.grMod_of_smul_of] at hkne
  have hnk : p * d + k = n := by
    by_contra h
    exact hkne (DirectSum.of_eq_of_ne (p * d + k) n _ (Ne.symm h))
  exact Finset.mem_image.mpr ⟨k, hk, hnk⟩

/-- **Grading torsion lemma**: if a nonzero polynomial `P ∈ κ[T]` annihilates `z : GrMod p q`,
then some power `(grS p q)^r` annihilates `z`. -/
theorem exists_grS_pow_smul_eq_zero_of_poly_smul_eq_zero {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p)
    {P : Polynomial L.κ} (hP : P ≠ 0) {z : L.GrMod p q}
    (hz : L.polyToGrRing p q hq hqp P • z = 0) :
    ∃ r : ℕ, L.grS p q ^ r • z = 0 := by
  classical
  have hp : 1 ≤ p := by omega
  have hmain : ∀ N : ℕ, ∀ z : L.GrMod p q, z.support.card ≤ N →
      L.polyToGrRing p q hq hqp P • z = 0 → ∃ r : ℕ, L.grS p q ^ r • z = 0 := by
    intro N; induction N with
    | zero =>
      intro z hcard _
      have hz0 : z = 0 :=
        DFinsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
      exact ⟨0, by rw [hz0, smul_zero]⟩
    | succ N ih =>
      intro z hcard hzP
      by_cases hz0 : z = 0
      · exact ⟨0, by rw [hz0, smul_zero]⟩
      · have hne : z.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (mt DFinsupp.support_eq_empty.mp hz0)
        let m : ℕ := z.support.max' hne
        have hm_mem : m ∈ z.support := Finset.max'_mem _ hne
        have hm_le : ∀ k ∈ z.support, k ≤ m := fun k hk ↦ Finset.le_max' _ k hk
        let d : ℕ := P.natDegree
        let c : L.κ := P.leadingCoeff
        have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
        have hcomp : (L.polyToGrRing p q hq hqp P • z) (p * d + m) = 0 := by rw [hzP]; rfl
        have hPsum : L.polyToGrRing p q hq hqp P =
            ∑ i ∈ P.support, L.kappaToGrRing hq (P.coeff i) * L.grS p q ^ i := by
          conv_lhs => rw [Polynomial.as_sum_support P]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ L.polyToGrRing_monomial p q hq hqp i (P.coeff i)
        have hterm0 : ∀ i ∈ P.support, ∀ k ∈ z.support, (i ≠ d ∨ k ≠ m) →
            ((L.kappaToGrRing hq (P.coeff i) * L.grS p q ^ i) •
              DirectSum.of (L.GrM p q) k (z k)) (p * d + m) = 0 := by
          intro i hi k hk hne'
          obtain ⟨w, hw⟩ := L.monomial_smul_of p q hq i k (P.coeff i) (z k)
          rw [hw]
          have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
          have hk_le : k ≤ m := hm_le k hk
          have hlt : p * i + k < p * d + m := by
            rcases hne' with hid | hkm
            · have : i < d := lt_of_le_of_ne hi_le hid
              have : p * i + p ≤ p * d := by nlinarith
              omega
            · have : k < m := lt_of_le_of_ne hk_le hkm
              have : p * i ≤ p * d := Nat.mul_le_mul_left p hi_le
              omega
          exact DirectSum.of_eq_of_ne (p * i + k) (p * d + m) w (ne_of_gt hlt)
        have htop_eq : (L.polyToGrRing p q hq hqp P • z) (p * d + m) =
            ((L.kappaToGrRing hq c * L.grS p q ^ d) •
              DirectSum.of (L.GrM p q) m (z m)) (p * d + m) := by
          rw [hPsum]
          conv_lhs => rw [← DirectSum.sum_support_of z]
          rw [Finset.sum_smul, dfinsupp_sum_apply]
          have hd_mem : d ∈ P.support := Polynomial.natDegree_mem_support_of_ne_zero hP
          rw [Finset.sum_eq_single d]
          · rw [Finset.smul_sum, dfinsupp_sum_apply, Finset.sum_eq_single m]
            · rfl
            · intro k hk hkm; exact hterm0 d hd_mem k hk (Or.inr hkm)
            · intro hm'; exact absurd hm_mem hm'
          · intro i hi hid
            rw [Finset.smul_sum, dfinsupp_sum_apply]
            exact Finset.sum_eq_zero fun k hk ↦ hterm0 i hi k hk (Or.inl hid)
          · intro hd'; exact absurd hd_mem hd'
        rw [htop_eq] at hcomp
        have htop_zero : (L.kappaToGrRing hq c * L.grS p q ^ d) •
            DirectSum.of (L.GrM p q) m (z m) = 0 := by
          obtain ⟨w, hw⟩ := L.monomial_smul_of p q hq d m c (z m)
          rw [hw] at hcomp ⊢
          have hw0 : w = 0 := by simpa [DirectSum.of_eq_same] using hcomp
          rw [hw0, map_zero]
        have hgrS_top : L.grS p q ^ d • DirectSum.of (L.GrM p q) m (z m) = 0 := by
          have := congrArg (fun x ↦ L.kappaToGrRing (p := p) hq c⁻¹ • x) htop_zero
          simp only [smul_zero, smul_smul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne,
            map_one, one_mul] at this
          exact this
        let z' : L.GrMod p q := z - DirectSum.of (L.GrM p q) m (z m)
        have hgrS_eq : L.grS p q ^ d • z = L.grS p q ^ d • z' := by
          dsimp only [z']; rw [smul_sub, hgrS_top, sub_zero]
        have hz'_supp : z'.support ⊆ z.support.erase m := by
          intro k hk
          have hkne : z' k ≠ 0 := DFinsupp.mem_support_iff.mp hk
          by_cases hkm : k = m
          · subst hkm; exfalso; apply hkne
            simp [z', DirectSum.of_eq_same]
          · refine Finset.mem_erase.mpr ⟨hkm, DFinsupp.mem_support_iff.mpr ?_⟩
            intro hzk; apply hkne
            simp [z', hzk, DirectSum.of_eq_of_ne m k _ hkm]
        have hcard' : (L.grS p q ^ d • z).support.card ≤ N := by
          rw [hgrS_eq]
          calc (L.grS p q ^ d • z').support.card
              ≤ (z'.support.image (p * d + ·)).card :=
                Finset.card_le_card (L.support_grS_pow_smul_subset p q d z')
            _ ≤ z'.support.card := Finset.card_image_le
            _ ≤ (z.support.erase m).card := Finset.card_le_card hz'_supp
            _ = z.support.card - 1 := Finset.card_erase_of_mem hm_mem
            _ ≤ N := by omega
        have hzP' : L.polyToGrRing p q hq hqp P • (L.grS p q ^ d • z) = 0 := by
          have hcomm : L.polyToGrRing p q hq hqp P * L.grS p q ^ d =
              L.grS p q ^ d * L.polyToGrRing p q hq hqp P := by
            induction d with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, ← mul_assoc, ihk, mul_assoc, ← L.grS_comm, ← mul_assoc]
          rw [smul_smul, hcomm, ← smul_smul, hzP, smul_zero]
        obtain ⟨r, hr⟩ := ih (L.grS p q ^ d • z) hcard' hzP'
        exact ⟨r + d, by rw [pow_add, mul_smul, hr]⟩
  exact hmain z.support.card z le_rfl hz

/-- Abbreviation for the rational function field `K = Frac(κ[T])`. -/
abbrev RatFuncK : Type u := FractionRing (Polynomial L.κ)

/-- The localized graded module `W_K = (κ[T] \ {0})⁻¹ GrMod p q`. -/
abbrev WK (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) : Type u :=
  @LocalizedModule (Polynomial L.κ) _ (nonZeroDivisors (Polynomial L.κ))
    (L.GrMod p q) _ (L.polyModGrMod p q hq hqp)

/-- `Subsingleton (WK p q hq hqp)` holds iff `(p : ℝ) / q ∈ E L`. -/
theorem subsingleton_WK_iff {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) :
    Subsingleton (L.WK p q hq hqp) ↔ ((p : ℝ) / q) ∈ L.E := by
  have hp : 1 ≤ p := by omega
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  have _ : Module.Finite (L.GrRing p q) (L.GrMod p q) := L.moduleFinite_grMod p q
  rw [L.rat_mem_E_iff hp hq]
  constructor
  · intro hsub
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.GrRing p q) (M := L.GrMod p q)
    have hgen : ∀ z ∈ S, ∃ r : ℕ, L.grS p q ^ r • z = 0 := by
      intro z _
      have h0 : LocalizedModule.mk z (1 : nonZeroDivisors (Polynomial L.κ)) = 0 :=
        Subsingleton.elim _ _
      rw [LocalizedModule.zero_mk 1 |>.symm, LocalizedModule.mk_eq] at h0
      obtain ⟨P, hP⟩ := h0
      simp only [one_smul, smul_zero] at hP
      have hPne : (P : Polynomial L.κ) ≠ 0 := nonZeroDivisors.ne_zero P.2
      exact L.exists_grS_pow_smul_eq_zero_of_poly_smul_eq_zero hq hqp hPne hP
    choose r hr using hgen
    let k : ℕ := max 1 (S.attach.sup fun z ↦ r z.1 z.2)
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    refine ⟨k, hk_pos, (L.sPowSubmodule_le_GM_iff_grS_pow_smul_eq_zero p q k).mpr fun z ↦ ?_⟩
    have hz : z ∈ Submodule.span (L.GrRing p q) (S : Set (L.GrMod p q)) := by rw [hS]; trivial
    refine Submodule.span_induction (p := fun z _ ↦ L.grS p q ^ k • z = 0) ?_ ?_ ?_ ?_ hz
    · intro x hx
      have hrle : r x hx ≤ k :=
        (Finset.le_sup (f := fun z : {x // x ∈ S} ↦ r z.1 z.2)
          (Finset.mem_attach S ⟨x, hx⟩)).trans (le_max_right _ _)
      rw [← Nat.sub_add_cancel hrle, pow_add, mul_smul, hr x hx, smul_zero]
    · exact smul_zero _
    · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
    · intro a x _ hx
      have hcomm : L.grS p q ^ k * a = a * L.grS p q ^ k := by
        induction k with
        | zero => simp
        | succ n ihn => rw [pow_succ, mul_assoc, L.grS_comm, ← mul_assoc, ihn, mul_assoc]
      rw [smul_smul, hcomm, ← smul_smul, hx, smul_zero]
  · rintro ⟨k, _, hle⟩
    have hkill := (L.sPowSubmodule_le_GM_iff_grS_pow_smul_eq_zero p q k).mp hle
    refine ⟨fun x y ↦ ?_⟩
    induction x using LocalizedModule.induction_on with
    | h m₁ s₁ =>
      induction y using LocalizedModule.induction_on with
      | h m₂ s₂ =>
        rw [LocalizedModule.mk_eq]
        have hXk : (Polynomial.X : Polynomial L.κ) ^ k ∈ nonZeroDivisors (Polynomial L.κ) :=
          mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k Polynomial.X_ne_zero)
        refine ⟨⟨Polynomial.X ^ k, hXk⟩, ?_⟩
        change L.polyToGrRing p q hq hqp (Polynomial.X ^ k) • (s₂ • m₁) =
          L.polyToGrRing p q hq hqp (Polynomial.X ^ k) • (s₁ • m₂)
        rw [map_pow, L.polyToGrRing_X, hkill, hkill]

/-- No `L.ℓ + 1` vectors in `WK p q hq hqp` can be `RatFuncK`-linearly independent. -/
private theorem not_linearIndependent_WK {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p)
    (v : Fin (L.ℓ + 1) → L.WK p q hq hqp) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    ¬ LinearIndependent L.RatFuncK v := by
  classical
  have hp : 1 ≤ p := by omega
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  dsimp only
  intro hli
  have hrep : ∀ i : Fin (L.ℓ + 1),
      ∃ (w : L.GrMod p q) (s : nonZeroDivisors (Polynomial L.κ)),
        v i = LocalizedModule.mk w s := fun i ↦
    LocalizedModule.induction_on (fun w s ↦ ⟨w, s, rfl⟩) (v i)
  choose w s hvs using hrep
  -- Each `w i` is supported below some `D * p`.
  let M_deg : ℕ := Finset.univ.sup fun i : Fin (L.ℓ + 1) ↦ (w i).support.sup id
  let D : ℕ := M_deg + 1
  have hw_supp : ∀ i : Fin (L.ℓ + 1), ∀ n ∈ (w i).support, n < p * D := by
    intro i n hn
    have h1 : n ≤ (w i).support.sup id := Finset.le_sup (f := id) hn
    have h2 : (w i).support.sup id ≤ M_deg :=
      Finset.le_sup (f := fun i ↦ (w i).support.sup id) (Finset.mem_univ i)
    have h3 : n < D := by omega
    nlinarith
  let N : ℕ := D * L.ℓ + 1
  -- Consider the `κ`-linearly independent family `(i, j) ↦ grS^j • w i` in low degrees.
  let target := ∀ n : Fin (p * (D + N)), L.GrM p q n.1
  let _ : ∀ n : Fin (p * (D + N)), Module L.κ (L.GrM p q n.1) :=
    fun n ↦ L.grMModuleKappa hq n.1
  let _ : ∀ n : Fin (p * (D + N)), Module.Finite L.κ (L.GrM p q n.1) :=
    fun n ↦ L.finite_grM hp hq n.1
  let φ : Fin (L.ℓ + 1) × Fin N → target := fun ij n ↦ (L.grS p q ^ ij.2.1 • w ij.1) n.1
  have hφ_li : LinearIndependent L.κ φ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Lift `∑ (i, j), g (i, j) • grS^j • w i = 0` in `GrMod p q`.
    let P : Fin (L.ℓ + 1) → Polynomial L.κ := fun i ↦
      ∑ j : Fin N, Polynomial.monomial j.1 (g (i, j))
    have hsum_zero : ∑ i : Fin (L.ℓ + 1), L.polyToGrRing p q hq hqp (P i) • w i = 0 := by
      ext n
      rw [dfinsupp_sum_apply, DFinsupp.zero_apply]
      change ∑ i : Fin (L.ℓ + 1), (L.polyToGrRing p q hq hqp (P i) • w i) n = 0
      let _ : Module L.κ (L.GrM p q n) := L.grMModuleKappa hq n
      have hkap : ∀ (c : L.κ) (z : L.GrMod p q),
          (L.kappaToGrRing (p := p) hq c • z) n = c • z n := by
        intro c z
        induction z using DirectSum.induction_on with
        | zero => simp
        | add z₁ z₂ ih₁ ih₂ => simp [smul_add, ih₁, ih₂]
        | of k y =>
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          rw [← (L.ρ_surj c).choose_spec, L.kappaToGrRing_rho hq, L.grMod_of_smul_of]
          change (DirectSum.of (L.GrM p q) (0 + k)
            (L.grMSmul p q 0 k (L.mkGrR p q 0 _) (L.mkGrM p q k u))) n = _
          rw [L.grMSmul_mk]
          by_cases hkn : k = n
          · subst hkn
            have hof_k : ∀ {a b : ℕ} (h : a = b) (x : L.GrM p q a),
                DirectSum.of (L.GrM p q) a x = DirectSum.of (L.GrM p q) b (h ▸ x) := by
              rintro a _ rfl x; rfl
            have hmk : ∀ {a b : ℕ} (h : a = b) (m : L.M) (hm : m ∈ L.GM p q a),
                h ▸ L.mkGrM p q a ⟨m, hm⟩ = L.mkGrM p q b ⟨m, h ▸ hm⟩ := by
              rintro a _ rfl m hm; rfl
            rw [hof_k (zero_add k), DirectSum.of_eq_same, DirectSum.of_eq_same,
              hmk (zero_add k)]
            exact (L.moduleKappaOfI1Zero_smul (N := L.GrM p q k)
              (fun _ hr x ↦ L.I1_smul_grM_eq_zero hq k hr x)
              (L.ρ_surj c).choose (L.mkGrM p q k u)).symm
          · rw [DirectSum.of_eq_of_ne (0 + k) n _ (by omega),
              DirectSum.of_eq_of_ne k n _ (Ne.symm hkn), smul_zero]
      by_cases hn : n < p * (D + N)
      · have hgn := congrFun hg ⟨n, hn⟩
        dsimp only [target] at hgn
        simp only [Finset.sum_apply, Pi.smul_apply] at hgn
        change ∑ x, g x • φ x ⟨n, hn⟩ = 0 at hgn
        rw [← hgn, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [P]
        rw [map_sum, Finset.sum_smul, dfinsupp_sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [L.polyToGrRing_monomial p q hq hqp j.1 (g (i, j)), mul_smul]
        exact hkap (g (i, j)) (L.grS p q ^ j.1 • w i)
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        dsimp only [P]
        rw [map_sum, Finset.sum_smul, dfinsupp_sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [L.polyToGrRing_monomial p q hq hqp j.1 (g (i, j)), mul_smul]
        have hsub : (L.grS p q ^ j.1 • w i) n = 0 := by
          by_contra hne2
          have hmem2 := L.support_grS_pow_smul_subset p q j.1 (w i)
            (DFinsupp.mem_support_iff.mpr hne2)
          obtain ⟨k, hk, hkn⟩ := Finset.mem_image.mp hmem2
          have hklt := hw_supp i k hk
          have hjlt : j.1 < N := j.2
          have : n < p * (D + N) := by nlinarith
          exact hn this
        rw [hkap, hsub, smul_zero]
    -- Push `∑ i, P i • w i = 0` to `WK hq`: `∑ i, (P i * s i) • v i = 0`!
    have hKsum : ∑ i : Fin (L.ℓ + 1),
        (algebraMap (Polynomial L.κ) L.RatFuncK (P i * (s i : Polynomial L.κ))) • v i = 0 := by
      have hterm : ∀ i : Fin (L.ℓ + 1),
          (algebraMap (Polynomial L.κ) L.RatFuncK (P i * (s i : Polynomial L.κ))) • v i =
            LocalizedModule.mk (P i • w i) (1 : nonZeroDivisors (Polynomial L.κ)) := by
        intro i
        rw [hvs i, map_mul, mul_smul]
        have hs_cancel :
            (algebraMap (Polynomial L.κ) L.RatFuncK (s i : Polynomial L.κ)) •
              LocalizedModule.mk (w i) (s i) =
            LocalizedModule.mk (w i) (1 : nonZeroDivisors (Polynomial L.κ)) := by
          change Localization.mk (s i : Polynomial L.κ) 1 • LocalizedModule.mk (w i) (s i) = _
          rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
          exact ⟨1, by simp; rfl⟩
        rw [hs_cancel]
        change Localization.mk (P i) 1 • LocalizedModule.mk (w i) 1 = _
        rw [LocalizedModule.mk_smul_mk, one_mul]
      simp_rw [hterm]
      have hlin := map_sum (LocalizedModule.mkLinearMap (nonZeroDivisors (Polynomial L.κ))
        (L.GrMod p q)) (fun i ↦ P i • w i) Finset.univ
      change ∑ i : Fin (L.ℓ + 1), LocalizedModule.mkLinearMap _ _ (P i • w i) = 0
      rw [← hlin]
      change LocalizedModule.mkLinearMap _ _ (∑ i, L.polyToGrRing p q hq hqp (P i) • w i) = 0
      rw [hsum_zero, map_zero]
    have hcoeff0 := (Fintype.linearIndependent_iff.mp hli) _ hKsum
    intro ⟨i, j⟩
    have hPi0 : P i = 0 := by
      have h1 := hcoeff0 i
      have h2 : P i * (s i : Polynomial L.κ) = 0 :=
        IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by simpa using h1)
      exact (mul_eq_zero.mp h2).resolve_right (nonZeroDivisors.ne_zero (s i).2)
    have hjc : (P i).coeff j.1 = g (i, j) := by
      dsimp only [P]
      have hsum_c : (∑ j' : Fin N, Polynomial.monomial j'.1 (g (i, j'))).coeff j.1 =
          ∑ j' : Fin N, (Polynomial.monomial j'.1 (g (i, j'))).coeff j.1 :=
        map_sum (Polynomial.lcoeff L.κ j.1) _ _
      rw [hsum_c, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← hjc, hPi0, Polynomial.coeff_zero]
  -- Compare `Fintype.card (Fin (L.ℓ + 1) × Fin N)` with `finrank L.κ target`.
  have hcard_le : Fintype.card (Fin (L.ℓ + 1) × Fin N) ≤ Module.finrank L.κ target :=
    hφ_li.fintype_card_le_finrank
  have hfin_target : Module.finrank L.κ target =
      ∑ n : Fin (p * (D + N)),
        let _ : Module L.κ (L.GrM p q n.1) := L.grMModuleKappa hq n.1
        Module.finrank L.κ (L.GrM p q n.1) :=
    Module.finrank_pi_fintype L.κ
  have hsum_eq : (∑ n : Fin (p * (D + N)),
        let _ : Module L.κ (L.GrM p q n.1) := L.grMModuleKappa hq n.1
        Module.finrank L.κ (L.GrM p q n.1)) =
      ∑ n ∈ Finset.range (p * (D + N)),
        let _ : Module L.κ (L.GrM p q n) := L.grMModuleKappa hq n
        Module.finrank L.κ (L.GrM p q n) :=
    Fin.sum_univ_eq_sum_range (fun n ↦
      let _ : Module L.κ (L.GrM p q n) := L.grMModuleKappa hq n
      Module.finrank L.κ (L.GrM p q n)) (p * (D + N))
  have hbound : Module.finrank L.κ target ≤ (D + N) * L.ℓ := by
    rw [hfin_target, hsum_eq]; exact L.sum_finrank_grM_le hp hq (D + N)
  have hcontra : (L.ℓ + 1) * N ≤ (D + N) * L.ℓ := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard_le.trans hbound
  dsimp only [N] at hcontra
  nlinarith

/-- `WK p q hq hqp` is finite-dimensional over `RatFuncK` of dimension `≤ L.ℓ`. -/
theorem finite_and_finrank_WK_le {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    Module.Finite L.RatFuncK (L.WK p q hq hqp) ∧
      Module.finrank L.RatFuncK (L.WK p q hq hqp) ≤ L.ℓ := by
  classical
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let b := Module.Basis.ofVectorSpace L.RatFuncK (L.WK p q hq hqp)
  let ι := Module.Basis.ofVectorSpaceIndex L.RatFuncK (L.WK p q hq hqp)
  have hmk : Cardinal.mk ι ≤ (L.ℓ : Cardinal) := by
    by_contra hgt
    have hlt : (L.ℓ : Cardinal) < Cardinal.mk ι := lt_of_not_ge hgt
    have hle : ((L.ℓ + 1 : ℕ) : Cardinal) ≤ Cardinal.mk ι := by
      rcases lt_or_ge (Cardinal.mk ι) Cardinal.aleph0 with hfin | hinf
      · have _ : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hfin
        have _ : Fintype ι := Fintype.ofFinite ι
        rw [Cardinal.mk_fintype] at hlt ⊢
        exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hlt)
      · exact (Cardinal.natCast_lt_aleph0 (n := L.ℓ + 1)).le.trans hinf
    have hle' : Cardinal.mk (ULift.{u} (Fin (L.ℓ + 1))) ≤ Cardinal.mk ι := by
      simpa [Cardinal.mk_uLift] using hle
    rw [Cardinal.le_def] at hle'
    obtain ⟨e⟩ := hle'
    exact L.not_linearIndependent_WK hq hqp (b ∘ e ∘ ULift.up)
      (b.linearIndependent.comp (e ∘ ULift.up) (e.injective.comp ULift.up_injective))
  have hfin_idx : Finite ι :=
    Cardinal.lt_aleph0_iff_finite.mp (lt_of_le_of_lt hmk (Cardinal.natCast_lt_aleph0 (n := L.ℓ)))
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b]
  have hcard_le : (Fintype.card ι : Cardinal.{u}) ≤ (L.ℓ : Cardinal.{u}) := by
    simpa [Cardinal.mk_fintype] using hmk
  exact Nat.cast_le.mp hcard_le

/-! ### 3. Trace Proof that `2 ∈ E L` -/

/-- Upgrading a `Polynomial L.κ`-linear map on `GrMod p q` to a `RatFuncK`-linear map on `WK`. -/
noncomputable def liftEndWK {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p)
    (f : @LinearMap (Polynomial L.κ) (Polynomial L.κ) _ _ (RingHom.id _)
      (L.GrMod p q) (L.GrMod p q) _ _ (L.polyModGrMod p q hq hqp) (L.polyModGrMod p q hq hqp)) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    L.WK p q hq hqp →ₗ[L.RatFuncK] L.WK p q hq hqp :=
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  let S := nonZeroDivisors (Polynomial L.κ)
  { toFun := IsLocalizedModule.map S (LocalizedModule.mkLinearMap S (L.GrMod p q))
      (LocalizedModule.mkLinearMap S (L.GrMod p q)) f
    map_add' := map_add _
    map_smul' := fun c x ↦ by
      induction c using Localization.induction_on with
      | H r_t =>
        rcases r_t with ⟨r, t⟩
        induction x using LocalizedModule.induction_on with
        | h m s =>
          simp only [RingHom.id_apply, LocalizedModule.mk_smul_mk,
            IsLocalizedModule.map_LocalizedModules, map_smul] }

/-- Evaluation formula for `liftEndWK` on `LocalizedModule.mk m s`. -/
theorem liftEndWK_mk {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p)
    (f : @LinearMap (Polynomial L.κ) (Polynomial L.κ) _ _ (RingHom.id _)
      (L.GrMod p q) (L.GrMod p q) _ _ (L.polyModGrMod p q hq hqp) (L.polyModGrMod p q hq hqp))
    (m : L.GrMod p q) (s : nonZeroDivisors (Polynomial L.κ)) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    L.liftEndWK hq hqp f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := by
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  exact IsLocalizedModule.map_LocalizedModules (nonZeroDivisors (Polynomial L.κ)) f m s

/-- Left multiplication by any `r : GrRing p q` induces a `RatFuncK`-linear endomorphism of `WK`. -/
noncomputable def mulEndWK {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) (r : L.GrRing p q) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    L.WK p q hq hqp →ₗ[L.RatFuncK] L.WK p q hq hqp :=
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  L.liftEndWK hq hqp
    { toFun := fun z ↦ r • z
      map_add' := fun z₁ z₂ ↦ smul_add r z₁ z₂
      map_smul' := fun P z ↦ by
        simp only [RingHom.id_apply]
        change r • (L.polyToGrRing p q hq hqp P • z) = L.polyToGrRing p q hq hqp P • (r • z)
        rw [smul_smul, smul_smul, L.polyToGrRing_comm p q hq hqp P r] }

/-- Evaluation formula for `mulEndWK` on `LocalizedModule.mk m s`. -/
theorem mulEndWK_mk {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) (r : L.GrRing p q)
    (m : L.GrMod p q) (s : nonZeroDivisors (Polynomial L.κ)) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    L.mulEndWK hq hqp r (LocalizedModule.mk m s) = LocalizedModule.mk (r • m) s := by
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  exact L.liftEndWK_mk hq hqp _ m s

/-- `mulEndWK` is a ring homomorphism `GrRing p q →+* Module.End RatFuncK (WK p q hq hqp)`. -/
noncomputable def mulEndWKHom {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    L.GrRing p q →+* Module.End L.RatFuncK (L.WK p q hq hqp) :=
  let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
  { toFun := L.mulEndWK hq hqp
    map_one' := by
      ext x; induction x using LocalizedModule.induction_on with
      | h m s =>
        simp only [one_apply_eq_self, L.mulEndWK_mk, one_smul]
    map_mul' := fun r₁ r₂ ↦ by
      ext x; induction x using LocalizedModule.induction_on with
      | h m s =>
        simp only [mul_apply_eq_comp, L.mulEndWK_mk, mul_smul]
    map_zero' := by
      ext x; induction x using LocalizedModule.induction_on with
      | h m s =>
        simp only [LinearMap.zero_apply, L.mulEndWK_mk, zero_smul, LocalizedModule.zero_mk]
    map_add' := fun r₁ r₂ ↦ by
      ext x; induction x using LocalizedModule.induction_on with
      | h m s =>
        simp only [LinearMap.add_apply, L.mulEndWK_mk]
        rw [add_smul, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [smul_add, mul_smul]⟩ }

/-- Underlying linear map of `mulEndWKHom`. -/
theorem mulEndWKHom_apply {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) (r : L.GrRing p q) :
    let _ : Module (Polynomial L.κ) (L.GrMod p q) := L.polyModGrMod p q hq hqp
    L.mulEndWKHom hq hqp r = L.mulEndWK hq hqp r := by
  rfl

/-- `2 ∈ E L`, proved by taking the `RatFuncK`-trace of `[grA 2 1, grB 2 1]` on `WK`. -/
theorem two_mem_E : (2 : ℝ) ∈ L.E := by
  have h12 : (1 : ℕ) < 2 := by omega
  have hq : (1 : ℕ) ≤ 1 := le_rfl
  let _ : Module (Polynomial L.κ) (L.GrMod 2 1) := L.polyModGrMod 2 1 hq h12
  obtain ⟨hfin, _⟩ := L.finite_and_finrank_WK_le (p := 2) (q := 1) hq h12
  have hcomm_ring : L.grA 2 1 * L.grB 2 1 - L.grB 2 1 * L.grA 2 1 =
      L.polyToGrRing 2 1 hq h12 (Polynomial.C (L.ρ L.c) * Polynomial.X) := by
    rw [map_mul, L.polyToGrRing_C, L.polyToGrRing_X, L.kappaToGrRing_rho hq L.c]
    rw [L.grA_def, L.grB_def, L.grS_def]
    rw [L.grRing_of_mul_of, L.grRing_of_mul_of, L.grRing_of_mul_of]
    change DirectSum.of _ (1 + 1) (L.grRMul 2 1 1 1 (L.mkGrR 2 1 1 _) (L.mkGrR 2 1 1 _)) -
        DirectSum.of _ (1 + 1) (L.grRMul 2 1 1 1 (L.mkGrR 2 1 1 _) (L.mkGrR 2 1 1 _)) =
      DirectSum.of _ (0 + 2) (L.grRMul 2 1 0 2 (L.mkGrR 2 1 0 _) (L.mkGrR 2 1 2 _))
    rw [L.grRMul_mk, L.grRMul_mk, L.grRMul_mk, ← map_sub, ← map_sub]
    refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext rfl (heq_of_eq ?_))
    refine congrArg (L.mkGrR 2 1 2) (Subtype.ext ?_)
    change L.a * L.b - L.b * L.a = L.c * L.s
    rw [L.comm_ab, L.s_central]
  let φ := L.mulEndWKHom (p := 2) (q := 1) hq h12
  let A : Module.End L.RatFuncK (L.WK 2 1 hq h12) := φ (L.grA 2 1)
  let B : Module.End L.RatFuncK (L.WK 2 1 hq h12) := φ (L.grB 2 1)
  have hAB : A * B - B * A =
      (algebraMap (Polynomial L.κ) L.RatFuncK (Polynomial.C (L.ρ L.c) * Polynomial.X)) •
        (LinearMap.id : Module.End L.RatFuncK (L.WK 2 1 hq h12)) := by
    have h1 : A * B - B * A =
        φ (L.polyToGrRing 2 1 hq h12 (Polynomial.C (L.ρ L.c) * Polynomial.X)) := by
      rw [← hcomm_ring, map_sub, map_mul, map_mul]
    rw [h1]
    ext x
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change L.mulEndWK hq h12
          (L.polyToGrRing 2 1 hq h12 (Polynomial.C (L.ρ L.c) * Polynomial.X))
          (LocalizedModule.mk m s) =
        Localization.mk (Polynomial.C (L.ρ L.c) * Polynomial.X)
          (1 : nonZeroDivisors (Polynomial L.κ)) • LocalizedModule.mk m s
      rw [L.mulEndWK_mk, LocalizedModule.mk_smul_mk, one_mul]
      rfl
  have htr0 : LinearMap.trace L.RatFuncK (L.WK 2 1 hq h12) (A * B - B * A) = 0 :=
    ((LinearMap.trace L.RatFuncK (L.WK 2 1 hq h12)).map_sub (A * B) (B * A)).trans
      (by rw [LinearMap.trace_mul_comm, sub_self])
  rw [hAB, map_smul, LinearMap.trace_id, smul_eq_mul] at htr0
  have halg_ne : algebraMap (Polynomial L.κ) L.RatFuncK
      (Polynomial.C (L.ρ L.c) * Polynomial.X) ≠ 0 := by
    intro h0
    have h0' : Polynomial.C (L.ρ L.c) * Polynomial.X = 0 :=
      IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by rwa [map_zero])
    exact L.ρ_c_ne (Polynomial.C_eq_zero.mp ((mul_eq_zero.mp h0').resolve_right
      Polynomial.X_ne_zero))
  have hfin0 : (Module.finrank L.RatFuncK (L.WK 2 1 hq h12) : L.RatFuncK) = 0 :=
    (mul_eq_zero.mp htr0).resolve_left halg_ne
  have _ : CharZero L.RatFuncK := ⟨fun m n h ↦ by
    have hpoly : ((m : Polynomial L.κ)) = (n : Polynomial L.κ) :=
      IsFractionRing.injective (Polynomial L.κ) L.RatFuncK (by simpa using h)
    exact Nat.cast_injective hpoly⟩
  have hrank0 : Module.finrank L.RatFuncK (L.WK 2 1 hq h12) = 0 := Nat.cast_eq_zero.mp hfin0
  have hsub : Subsingleton (L.WK 2 1 hq h12) :=
    (Module.finrank_zero_iff (R := L.RatFuncK) (M := L.WK 2 1 hq h12)).mp hrank0
  have h21 : ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ∈ L.E :=
    (L.subsingleton_WK_iff (p := 2) (q := 1) hq h12).mp hsub
  simpa using h21

/-! ### 4. Homogeneous Minimal Primes and Length-Degree Bound -/

/-- Every minimal prime of a homogeneous ideal in `GrRing p q` (`2 * q < p`) is homogeneous. -/
theorem isHomogeneous_of_mem_minimalPrimes {p q : ℕ} (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    ∀ (J : Ideal (L.GrRing p q)),
      (∀ x ∈ J, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ J) →
      ∀ (𝔮 : Ideal (L.GrRing p q)), 𝔮 ∈ J.minimalPrimes →
      ∀ x ∈ 𝔮, ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮 := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  dsimp only
  intro J hJ 𝔮 h𝔮
  have h𝔮_prime : 𝔮.IsPrime := h𝔮.1.1
  have hJle : J ≤ 𝔮 := h𝔮.1.2
  -- Define the homogeneous core `𝔮* ⊆ 𝔮`.
  let 𝔮Star : Ideal (L.GrRing p q) :=
    { carrier := { x | ∀ n : ℕ, DirectSum.of (L.GrR p q) n (x n) ∈ 𝔮 }
      zero_mem' := fun n ↦ by simp
      add_mem' := fun hx hy n ↦ by
        rw [DFinsupp.add_apply, map_add]; exact 𝔮.add_mem (hx n) (hy n)
      smul_mem' := fun r x hx n ↦ by
        -- Expand `r * x` into homogeneous components.
        have hr : r = ∑ i ∈ DFinsupp.support r, DirectSum.of (L.GrR p q) i (r i) :=
          (DirectSum.sum_support_of r).symm
        have hx' : x = ∑ j ∈ DFinsupp.support x, DirectSum.of (L.GrR p q) j (x j) :=
          (DirectSum.sum_support_of x).symm
        have hcomp : DirectSum.of (L.GrR p q) n ((r * x) n) =
            ∑ i ∈ DFinsupp.support r, ∑ j ∈ DFinsupp.support x,
              if i + j = n then DirectSum.of (L.GrR p q) i (r i) *
                DirectSum.of (L.GrR p q) j (x j) else 0 := by
          have hrx : r * x = ∑ i ∈ DFinsupp.support r, ∑ j ∈ DFinsupp.support x,
              DirectSum.of (L.GrR p q) i (r i) * DirectSum.of (L.GrR p q) j (x j) := by
            conv_lhs => rw [hr, hx']
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          rw [hrx, dfinsupp_sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dfinsupp_sum_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [L.grRing_of_mul_of]
          by_cases hij : i + j = n
          · subst hij; simp
          · simp only [hij, ↓reduceIte,
              DirectSum.of_eq_of_ne (i + j) n _ (Ne.symm hij), map_zero]
        rw [smul_eq_mul, hcomp]
        refine 𝔮.sum_mem fun i _ ↦ 𝔮.sum_mem fun j _ ↦ ?_
        split_ifs
        · exact 𝔮.mul_mem_left _ (hx j)
        · exact zero_mem 𝔮 }
  have hle : 𝔮Star ≤ 𝔮 := fun x hx ↦ by
    rw [← DirectSum.sum_support_of x]; exact 𝔮.sum_mem fun i _ ↦ hx i
  have hJleStar : J ≤ 𝔮Star := fun x hx n ↦ hJle (hJ x hx n)
  have hprimeStar : 𝔮Star.IsPrime := by
    refine ⟨fun h1 ↦ h𝔮_prime.ne_top (eq_top_iff.mpr (h1 ▸ hle)), ?_⟩
    intro x y hxy
    by_contra hnot
    push Not at hnot
    obtain ⟨hx_not, hy_not⟩ := hnot
    have hex_x : ∃ m : ℕ, DirectSum.of (L.GrR p q) m (x m) ∉ 𝔮 := by
      by_contra hall; push Not at hall; exact hx_not hall
    have hex_y : ∃ n : ℕ, DirectSum.of (L.GrR p q) n (y n) ∉ 𝔮 := by
      by_contra hall; push Not at hall; exact hy_not hall
    let m := Nat.find hex_x
    let n := Nat.find hex_y
    have hm : DirectSum.of (L.GrR p q) m (x m) ∉ 𝔮 := Nat.find_spec hex_x
    have hn : DirectSum.of (L.GrR p q) n (y n) ∉ 𝔮 := Nat.find_spec hex_y
    have hm_lt : ∀ i < m, DirectSum.of (L.GrR p q) i (x i) ∈ 𝔮 :=
      fun i hi ↦ not_not.mp (Nat.find_min hex_x hi)
    have hn_lt : ∀ j < n, DirectSum.of (L.GrR p q) j (y j) ∈ 𝔮 :=
      fun j hj ↦ not_not.mp (Nat.find_min hex_y hj)
    have hprod_mem : DirectSum.of (L.GrR p q) (m + n) ((x * y) (m + n)) ∈ 𝔮 := hxy (m + n)
    have hcomp : DirectSum.of (L.GrR p q) (m + n) ((x * y) (m + n)) =
        ∑ i ∈ Finset.range (m + n + 1),
          DirectSum.of (L.GrR p q) i (x i) *
            DirectSum.of (L.GrR p q) (m + n - i) (y (m + n - i)) := by
      have hx' : x = ∑ i ∈ DFinsupp.support x, DirectSum.of (L.GrR p q) i (x i) :=
        (DirectSum.sum_support_of x).symm
      have hy' : y = ∑ j ∈ DFinsupp.support y, DirectSum.of (L.GrR p q) j (y j) :=
        (DirectSum.sum_support_of y).symm
      have hxy_eq : x * y = ∑ i ∈ DFinsupp.support x, ∑ j ∈ DFinsupp.support y,
          DirectSum.of (L.GrR p q) i (x i) * DirectSum.of (L.GrR p q) j (y j) := by
        conv_lhs => rw [hx', hy']
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      have hlhs : DirectSum.of (L.GrR p q) (m + n) ((x * y) (m + n)) =
          ∑ i ∈ DFinsupp.support x, ∑ j ∈ DFinsupp.support y,
            if i + j = m + n then
              DirectSum.of (L.GrR p q) i (x i) * DirectSum.of (L.GrR p q) j (y j)
            else 0 := by
        rw [hxy_eq, dfinsupp_sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dfinsupp_sum_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [L.grRing_of_mul_of]
        by_cases hij : i + j = m + n
        · simp only [hij, ↓reduceIte]; rw [← hij, DirectSum.of_eq_same]
        · simp only [hij, ↓reduceIte,
            DirectSum.of_eq_of_ne (i + j) (m + n) _ (Ne.symm hij), map_zero]
      rw [hlhs]
      let f : ℕ → L.GrRing p q := fun i ↦
        DirectSum.of (L.GrR p q) i (x i) * DirectSum.of (L.GrR p q) (m + n - i) (y (m + n - i))
      have hinner : ∀ i ∈ DFinsupp.support x,
          (∑ j ∈ DFinsupp.support y,
            if i + j = m + n then
              DirectSum.of (L.GrR p q) i (x i) * DirectSum.of (L.GrR p q) j (y j)
            else 0) =
          if i ∈ Finset.range (m + n + 1) then f i else 0 := by
        intro i _
        by_cases hi : i ∈ Finset.range (m + n + 1)
        · simp only [hi, ↓reduceIte]
          have hle_mn : i ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hmemy : m + n - i ∈ DFinsupp.support y
          · rw [Finset.sum_eq_single (m + n - i)]
            · simp only [show i + (m + n - i) = m + n by omega, ↓reduceIte, f]
            · intro j _ hj; simp only [show i + j ≠ m + n by omega, ↓reduceIte]
            · intro h; exact absurd hmemy h
          · rw [Finset.sum_eq_zero]
            · have hy0 : y (m + n - i) = 0 := DFinsupp.notMem_support_iff.mp hmemy
              simp [f, hy0]
            · intro j hj
              by_cases hij : i + j = m + n
              · exfalso; exact hmemy (by rwa [show m + n - i = j by omega])
              · simp only [hij, ↓reduceIte]
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hgt : m + n < i := by
            have := Finset.mem_range.not.mp hi; omega
          simp only [show i + j ≠ m + n by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      refine Finset.sum_subset (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_
      intro i hi hnotmem
      have hx0 : x i = 0 := by
        by_contra hne
        exact hnotmem (Finset.mem_filter.mpr ⟨DFinsupp.mem_support_iff.mpr hne, hi⟩)
      simp [f, hx0]
    have hm_mem : m ∈ Finset.range (m + n + 1) := Finset.mem_range.mpr (by omega)
    have hsplit := Finset.add_sum_erase (Finset.range (m + n + 1))
      (fun i ↦ DirectSum.of (L.GrR p q) i (x i) *
        DirectSum.of (L.GrR p q) (m + n - i) (y (m + n - i))) hm_mem
    have hrest_mem : ∑ i ∈ (Finset.range (m + n + 1)).erase m,
        DirectSum.of (L.GrR p q) i (x i) *
          DirectSum.of (L.GrR p q) (m + n - i) (y (m + n - i)) ∈ 𝔮 := by
      refine 𝔮.sum_mem fun i hi ↦ ?_
      have hne : i ≠ m := (Finset.mem_erase.mp hi).1
      have hi_lt : i < m + n + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact 𝔮.mul_mem_right _ (hm_lt i hlt)
      · exact 𝔮.mul_mem_left _ (hn_lt (m + n - i) (by omega))
    have hmn_mem :
        DirectSum.of (L.GrR p q) m (x m) * DirectSum.of (L.GrR p q) n (y n) ∈ 𝔮 := by
      rw [hcomp, ← hsplit] at hprod_mem
      have hsub := 𝔮.sub_mem hprod_mem hrest_mem
      rw [add_sub_cancel_right] at hsub
      have heq_y : DirectSum.of (L.GrR p q) (m + n - m) (y (m + n - m)) =
          DirectSum.of (L.GrR p q) n (y n) := by
        generalize hk : m + n - m = k
        have : k = n := by omega
        subst this; rfl
      rwa [heq_y] at hsub
    exact (h𝔮_prime.mem_or_mem hmn_mem).elim hm hn
  have heq : 𝔮Star = 𝔮 := le_antisymm hle (h𝔮.2 ⟨hprimeStar, hJleStar⟩ hle)
  intro x hx n
  have hx' : x ∈ 𝔮Star := heq ▸ hx
  exact hx' n

end LocalDeformation

/-- Lift a `B`-linear map to a `Localization S`-linear map on localizations. -/
private noncomputable def localizedMapLinear {B : Type*} [CommRing B] (S : Submonoid B)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module B M₁] [Module B M₂]
    (f : M₁ →ₗ[B] M₂) :
    LocalizedModule S M₁ →ₗ[Localization S] LocalizedModule S M₂ where
  toFun := IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M₁)
    (LocalizedModule.mkLinearMap S M₂) f
  map_add' := map_add _
  map_smul' c x := by
    induction c using Localization.induction_on with
    | H r_t =>
      rcases r_t with ⟨r, t⟩
      induction x using LocalizedModule.induction_on with
      | h m s =>
        simp only [RingHom.id_apply, LocalizedModule.mk_smul_mk,
          IsLocalizedModule.map_LocalizedModules, map_smul]

/-- For a field `K`, a commutative `K`-algebra `B`, a maximal ideal `𝔪` of `B`, and a
`K`-finite `B`-module `W`, `length_{B_𝔪}(W_𝔪) * dim_K(B / 𝔪) ≤ dim_K(W)` in `ℕ∞`. -/
theorem length_mul_finrank_le
    {K B W : Type*} [Field K] [CommRing B] [Algebra K B]
    (𝔪 : Ideal B) [𝔪.IsMaximal]
    [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W] [Module.Finite K W] :
    Module.length (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl W) *
      (Module.finrank K (B ⧸ 𝔪) : ℕ∞) ≤
    (Module.finrank K W : ℕ∞) := by
  classical
  -- Strong induction on `n = Module.finrank K W`.
  suffices h : ∀ n : ℕ, ∀ (M : Type _) [AddCommGroup M] [Module K M] [Module B M]
      [IsScalarTower K B M] [Module.Finite K M],
      Module.finrank K M = n →
      Module.length (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) *
        (Module.finrank K (B ⧸ 𝔪) : ℕ∞) ≤
      (Module.finrank K M : ℕ∞) from
    h (Module.finrank K W) W rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ _ _ _ _ hfinM
    by_cases hsub : Subsingleton M
    · have _ : Subsingleton (LocalizedModule 𝔪.primeCompl M) := ⟨fun x y ↦ by
        induction x using LocalizedModule.induction_on with
        | h m₁ s₁ =>
          induction y using LocalizedModule.induction_on with
          | h m₂ s₂ =>
            rw [Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0, LocalizedModule.zero_mk,
              LocalizedModule.zero_mk]⟩
      simp [Module.length_eq_zero]
    · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      -- Pick a nonzero `B`-submodule `S ≤ M` minimizing `Module.finrank K S`.
      have hex : ∃ k : ℕ, ∃ S : Submodule B M, S ≠ ⊥ ∧ Module.finrank K S = k :=
        ⟨Module.finrank K (⊤ : Submodule B M), ⊤, top_ne_bot, rfl⟩
      let k₀ := Nat.find hex
      obtain ⟨S, hS_ne, hS_dim⟩ := Nat.find_spec hex
      have hS_min : ∀ T : Submodule B M, T ≠ ⊥ → k₀ ≤ Module.finrank K T :=
        fun T hT ↦ Nat.find_min' hex ⟨T, hT, rfl⟩
      have _ : Module.Finite K S :=
        Module.Finite.of_injective (S.subtype.restrictScalars K) S.injective_subtype
      have hS_nt : Nontrivial S := by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
        exact ⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩
      -- `S` is a simple `B`-module.
      have hS_simple : IsSimpleModule B S := by
        have _ : Nontrivial (Submodule B S) :=
          ⟨⊥, ⊤, fun hbot ↦ by
            obtain ⟨x, y, hxy⟩ := hS_nt
            have hx : x ∈ (⊥ : Submodule B S) := by rw [hbot]; trivial
            have hy : y ∈ (⊥ : Submodule B S) := by rw [hbot]; trivial
            exact hxy (by rw [(Submodule.mem_bot _).mp hx, (Submodule.mem_bot _).mp hy])⟩
        rw [isSimpleModule_iff]
        refine ⟨fun T ↦ ?_⟩
        by_cases hT0 : T = ⊥
        · exact Or.inl hT0
        · right
          by_contra hTtop
          let T' : Submodule B M := T.map S.subtype
          have hT'_ne : T' ≠ ⊥ := by
            intro h0
            apply hT0
            rw [eq_bot_iff]
            intro x hx
            have hx' : S.subtype x ∈ (⊥ : Submodule B M) := h0 ▸ Submodule.mem_map_of_mem hx
            exact (Submodule.mem_bot _).mpr (S.injective_subtype ((Submodule.mem_bot _).mp hx'))
          have hT'_lt : T'.restrictScalars K < S.restrictScalars K := by
            refine lt_of_le_of_ne (fun x hx ↦ ?_) (fun heq ↦ hTtop ?_)
            · rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
            · rw [eq_top_iff]; intro x _
              have hxS : (x : M) ∈ T' := by
                change (x : M) ∈ T'.restrictScalars K; rw [heq]; exact x.2
              rcases Submodule.mem_map.mp hxS with ⟨y, hy, hyx⟩
              have : y = x := Subtype.ext hyx
              rwa [← this]
          have hlt_dim : Module.finrank K T' < Module.finrank K S :=
            Submodule.finrank_lt_finrank_of_lt hT'_lt
          have hge := hS_min T' hT'_ne
          omega
      obtain ⟨𝔫, h𝔫_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS_simple
      -- Exact sequence `0 → S → M → M ⧸ S → 0` localized at `𝔪`.
      have hfin_add : Module.finrank K (M ⧸ S) + Module.finrank K S = Module.finrank K M :=
        Submodule.finrank_quotient_add_finrank (S.restrictScalars K)
      have hS_pos : 0 < Module.finrank K S := Module.finrank_pos
      have hquot_lt : Module.finrank K (M ⧸ S) < n := by omega
      have hih := ih (Module.finrank K (M ⧸ S)) hquot_lt (M ⧸ S) rfl
      -- Short exact sequence of `Localization.AtPrime 𝔪`-modules.
      let fLoc := localizedMapLinear 𝔪.primeCompl S.subtype
      let gLoc := localizedMapLinear 𝔪.primeCompl S.mkQ
      have hf_inj : Function.Injective fLoc := by
        have hex0 := LocalizedModule.map_exact 𝔪.primeCompl
          (0 : (PUnit.{1} →ₗ[B] S)) S.subtype
          (fun x ↦ by
            simp only [LinearMap.zero_apply, Set.mem_range, exists_const, Submodule.coe_subtype,
              ZeroMemClass.coe_eq_zero]
            exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩)
        intro x y hxy
        have h0 : fLoc (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        obtain ⟨u, hu⟩ := (hex0 (x - y)).mp h0
        have hu0 : u = 0 := by
          induction u using LocalizedModule.induction_on with
          | h m s => rw [Subsingleton.elim m 0, LocalizedModule.zero_mk]
        rw [hu0, map_zero] at hu
        exact sub_eq_zero.mp hu.symm
      have hg_surj : Function.Surjective gLoc := by
        intro y
        induction y using LocalizedModule.induction_on with
        | h q s =>
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective S q
          exact ⟨LocalizedModule.mk m s, IsLocalizedModule.map_LocalizedModules _ _ _ _⟩
      have hex_loc : Function.Exact fLoc gLoc :=
        LocalizedModule.map_exact 𝔪.primeCompl S.subtype S.mkQ
          (LinearMap.exact_subtype_mkQ S)
      have hlen_add :
          Module.length (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl M) =
            Module.length (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl S) +
              Module.length (Localization.AtPrime 𝔪)
                (LocalizedModule 𝔪.primeCompl (M ⧸ S)) :=
        Module.length_eq_add_of_exact fLoc gLoc hf_inj hg_surj hex_loc
      rw [hlen_add, add_mul]
      by_cases hnm : 𝔫 = 𝔪
      · obtain rfl := hnm
        -- `S ≃ₗ[B] B ⧸ 𝔪`, so `S_𝔪` has length 1 and `dim_K S = dim_K(B/𝔪)`.
        have hS_fin : Module.finrank K S = Module.finrank K (B ⧸ 𝔫) :=
          (e.restrictScalars K).finrank_eq
        have hS_len :
            Module.length (Localization.AtPrime 𝔫) (LocalizedModule 𝔫.primeCompl S) = 1 := by
          have hS_loc_simple :
              IsSimpleModule (Localization.AtPrime 𝔫) (LocalizedModule 𝔫.primeCompl S) := by
            have hnt_loc : Nontrivial (LocalizedModule 𝔫.primeCompl S) := by
              refine ⟨LocalizedModule.mk (e.symm 1) 1, 0, fun h0 ↦ ?_⟩
              rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
              obtain ⟨c, hc⟩ := h0
              simp only [one_smul, smul_zero] at hc
              have hc1 : (c : B) • (1 : B ⧸ 𝔫) = 0 := by
                apply e.symm.injective; rw [map_smul, map_zero]; exact hc
              have hc_mem : (c : B) ∈ 𝔫 := by
                change Ideal.Quotient.mk 𝔫 ((c : B) * 1) = 0 at hc1
                rw [mul_one] at hc1
                exact Ideal.Quotient.eq_zero_iff_mem.mp hc1
              exact c.2 hc_mem
            have _ : Nontrivial (Submodule (Localization.AtPrime 𝔫)
                (LocalizedModule 𝔫.primeCompl S)) :=
              ⟨⊥, ⊤, fun hbot ↦ by
                obtain ⟨x, y, hxy⟩ := hnt_loc
                have hx : x ∈ (⊥ : Submodule (Localization.AtPrime 𝔫)
                    (LocalizedModule 𝔫.primeCompl S)) := by rw [hbot]; trivial
                have hy : y ∈ (⊥ : Submodule (Localization.AtPrime 𝔫)
                    (LocalizedModule 𝔫.primeCompl S)) := by rw [hbot]; trivial
                exact hxy (by rw [(Submodule.mem_bot _).mp hx, (Submodule.mem_bot _).mp hy])⟩
            rw [isSimpleModule_iff]
            refine ⟨fun T ↦ ?_⟩
            by_cases hT0 : T = ⊥
            · exact Or.inl hT0
            · right
              rw [eq_top_iff]
              obtain ⟨z, hzT, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT0
              have hgen : ∀ w : LocalizedModule 𝔫.primeCompl S, w ∈ T := by
                induction z using LocalizedModule.induction_on with
                | h m₁ s₁ =>
                  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e m₁)
                  have hm1 : m₁ = e.symm (Ideal.Quotient.mk 𝔫 b) := by
                    rw [hb, e.symm_apply_apply]
                  have hb_not : b ∉ 𝔫 := by
                    intro hbm
                    apply hz0
                    rw [hm1, Ideal.Quotient.eq_zero_iff_mem.mpr hbm, map_zero,
                      LocalizedModule.zero_mk]
                  intro w
                  induction w using LocalizedModule.induction_on with
                  | h m₂ s₂ =>
                    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e m₂)
                    have hm2 : m₂ = e.symm (Ideal.Quotient.mk 𝔫 a) := by
                      rw [ha, e.symm_apply_apply]
                    have hscale : Localization.mk (a * (s₁ : B)) (⟨b, hb_not⟩ * s₂) •
                        LocalizedModule.mk m₁ s₁ = LocalizedModule.mk m₂ s₂ := by
                      rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
                      refine ⟨1, ?_⟩
                      simp only [one_smul, hm1, hm2, Submonoid.smul_def, ← map_smul, mul_smul]
                      congr 1
                      change Ideal.Quotient.mk 𝔫 ((s₂ : B) * (a * ((s₁ : B) * b))) =
                        Ideal.Quotient.mk 𝔫 (b * ((s₂ : B) * ((s₁ : B) * a)))
                      congr 1; ring
                    rw [← hscale]
                    exact T.smul_mem _ hzT
              exact fun w _ ↦ hgen w
          exact Module.length_eq_one_iff.mpr hS_loc_simple
        rw [hS_len, one_mul]
        calc (Module.finrank K (B ⧸ 𝔫) : ℕ∞) +
              Module.length (Localization.AtPrime 𝔫)
                (LocalizedModule 𝔫.primeCompl (M ⧸ S)) *
                (Module.finrank K (B ⧸ 𝔫) : ℕ∞)
            ≤ (Module.finrank K S : ℕ∞) + (Module.finrank K (M ⧸ S) : ℕ∞) :=
              add_le_add (by rw [hS_fin]) hih
          _ = (Module.finrank K M : ℕ∞) := by
              rw [← Nat.cast_add, add_comm]; exact_mod_cast hfin_add
      · -- `𝔫 ≠ 𝔪`: some `c ∈ 𝔫 \ 𝔪` kills `S`, so `S_𝔪 = 0`.
        have hex_c : ∃ c : B, c ∈ 𝔫 ∧ c ∉ 𝔪 := by
          by_contra hall
          push Not at hall
          exact hnm (h𝔫_max.eq_of_le (Ideal.IsMaximal.ne_top ‹𝔪.IsMaximal›) hall)
        obtain ⟨c, hc𝔫, hc𝔪⟩ := hex_c
        have _ : Subsingleton (LocalizedModule 𝔪.primeCompl S) := ⟨fun x y ↦ by
          have hkill : ∀ z : S, c • z = 0 := fun z ↦ by
            apply e.injective; rw [map_smul, map_zero]
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e z)
            rw [← ha]
            change Ideal.Quotient.mk 𝔫 (c * a) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (𝔫.mul_mem_right a hc𝔫)
          induction x using LocalizedModule.induction_on with
          | h m₁ s₁ =>
            induction y using LocalizedModule.induction_on with
            | h m₂ s₂ =>
              rw [LocalizedModule.mk_eq]
              refine ⟨⟨c, hc𝔪⟩, ?_⟩
              simp only [Submonoid.smul_def, hkill]⟩
        rw [Module.length_eq_zero, zero_mul, zero_add]
        have hle_fin : Module.finrank K (M ⧸ S) ≤ Module.finrank K M := by omega
        exact hih.trans (by exact_mod_cast hle_fin)

end PaperLib.Gabber
