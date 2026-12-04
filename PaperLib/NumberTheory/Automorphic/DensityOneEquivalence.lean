module

public import PaperLib.NumberTheory.Automorphic.SparsePlaceIsolation
public import Mathlib.Algebra.Polynomial.BigOperators
public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# Dirichlet-Density Refinement of Strong Multiplicity One for Unitary Cuspidal $\mathrm{GL}_n$

Formalizes D. Ramakrishnan's Dirichlet-density refinement of the Jacquet–Shalika Strong
Multiplicity One theorem for unitary cuspidal automorphic representations of
$\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 2$), following D. Ramakrishnan (1994), *Pure motives and
automorphic forms*, in *Motives* (Seattle, 1991), Proc. Sympos. Pure Math. 55, Part 2, Amer. Math.
Soc., 411–446, Theorem 4.1.2, and H. Jacquet and J. A. Shalika (1981), *On Euler products and the
classification of automorphic representations II*, Amer. J. Math. 103, 777–815, Corollary 4.10:

1. **Unramified $\mathrm{GL}_n$ Satake parameters, local Euler factors, and Newton–Girard
   recovery**: `satakeTrace`, `satakePowerSum`, `satakeMultiset`, `satakeCharPoly`,
   `eulerReciprocal`, `localEulerFactor`, `contragredientSatake`, `twistSatake`,
   `IsTemperedSatake`, and `IsWeylEquivalent`, establishing full Weyl-orbit $S_n$-recovery of
   $(\alpha_1, \dots, \alpha_n) \in (\mathbb{C}^\times)^n$ from the power sums $p_1, \dots, p_n$
   (`isWeylEquivalent_iff_powerSum_eq`) and non-vanishing of $L_v(s, \pi)$ on
   $\mathrm{Re}(s) > 0$.
2. **Weighted Cauchy–Schwarz, fourth-moment isolation, and Ramakrishnan's Strong Multiplicity One**:
   `weightedPlaceSum_sq_le_mul_sq`, `HasFourthMomentLogBound`, `SatakeGlobalFamily`, `familyTrace`,
   `IsTemperedFamily`, `IsLrsBoundedFamily`, `IsSatakeCompatible`, `IsRankinSelbergDichotomy`, and
   `HasFourthMomentFamilyBound`, proving that if $\pi_1, \pi_2$ agree outside an exceptional set
   $T$ of upper Dirichlet density $\overline{\delta}(T) < 1 / (2 n^2)$ (either under tempered trace
   bounds or under the fourth-moment Rankin–Selberg bound), then $\pi_1 = \pi_2$ globally and
   $\pi_{1, w} \simeq \pi_{2, w}$ at every place $w$ (including $T$ and ramified/archimedean
   places), together with density-$1$ ($\overline{\delta}(T) = 0$), finite-exceptional-set
   (Jacquet–Shalika under LRS bounds), and quantitative separation-density $\ge 1 / (2 n^2)$
   corollaries.
3. **All-rank Satake ground realizations and quadratic-twist sharpness
   ($\overline{\delta} = 1 / 2$)**: `sixthRootPos`, `sixthRootNeg`, `unitTraceSatakeTuple`,
   `quadraticTwistFamily`, `rankTwoSatakeFamily`, and `rankThreeSatakeFamily`, realizing all
   predicates for every $n \ge 2$ and demonstrating quadratic-twist non-equivalence $\pi_2 = \pi_1
   \otimes \chi$ agreeing outside a set of density $1 / 2$ (where $1 / (2 n^2) \le 1 / 8 < 1 / 2$).
-/

@[expose] public section

open Complex Filter Finset Polynomial Set
open scoped ComplexConjugate Topology

namespace NumberTheory.Automorphic.DensityOneEquivalence

open NumberTheory.Automorphic.SparsePlaceIsolation

/-! ### 1. Unramified Satake Parameters, Local Euler Factors, and Newton–Girard Recovery -/

section SatakeParametersAndNewtonRecovery

/-- Unramified Hecke trace $a_\pi(v) = \sum_{j = 1}^n \alpha_j(v)$ of a Satake parameter tuple
$\alpha \in (\mathbb{C}^\times)^n$. -/
def satakeTrace {n : ℕ} (α : Fin n → ℂˣ) : ℂ :=
  ∑ j : Fin n, (α j : ℂ)

/-- Unfolding formula for `satakeTrace`. -/
@[scoped simp]
theorem satakeTrace_apply {n : ℕ} (α : Fin n → ℂˣ) :
    satakeTrace α = ∑ j : Fin n, (α j : ℂ) := rfl

/-- Degree-$k$ Satake power sum $p_k(\alpha) = \sum_{j = 1}^n \alpha_j^k$ ($k \in \mathbb{N}$). -/
def satakePowerSum {n : ℕ} (α : Fin n → ℂˣ) (k : ℕ) : ℂ :=
  ∑ j : Fin n, ((α j : ℂ)) ^ k

/-- At $k = 0$, the Satake power sum equals the rank $n$. -/
@[scoped simp]
theorem satakePowerSum_zero {n : ℕ} (α : Fin n → ℂˣ) :
    satakePowerSum α 0 = (n : ℂ) := by
  simp [satakePowerSum]

/-- At $k = 1$, the Satake power sum coincides with `satakeTrace`. -/
@[scoped simp]
theorem satakePowerSum_one {n : ℕ} (α : Fin n → ℂˣ) :
    satakePowerSum α 1 = satakeTrace α := by
  simp [satakePowerSum, satakeTrace]

/-- Unordered Satake multiset $\{\alpha_1, \dots, \alpha_n\}$ in $\mathbb{C}$ counted with
multiplicity. -/
def satakeMultiset {n : ℕ} (α : Fin n → ℂˣ) : Multiset ℂ :=
  (Finset.univ : Finset (Fin n)).val.map (fun j : Fin n ↦ (α j : ℂ))

/-- Cardinality of `satakeMultiset α` equals the rank $n$. -/
@[scoped simp]
theorem card_satakeMultiset {n : ℕ} (α : Fin n → ℂˣ) :
    (satakeMultiset α).card = n := by
  simp [satakeMultiset]

/-- Power sums of `satakeMultiset α` match `satakePowerSum α k` for every $k \in \mathbb{N}$. -/
theorem sum_map_pow_satakeMultiset {n : ℕ} (α : Fin n → ℂˣ) (k : ℕ) :
    ((satakeMultiset α).map (· ^ k)).sum = satakePowerSum α k := by
  simp [satakeMultiset, satakePowerSum, Fin.sum_ofFn]

/-- Monic Satake characteristic polynomial $\prod_{j = 1}^n (X - \alpha_j) \in \mathbb{C}[X]$. -/
noncomputable def satakeCharPoly {n : ℕ} (α : Fin n → ℂˣ) : ℂ[X] :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j : ℂ))

/-- Identification of `satakeCharPoly α` with the multiset linear-factor product over
`satakeMultiset α`. -/
theorem satakeCharPoly_eq_multiset_prod {n : ℕ} (α : Fin n → ℂˣ) :
    satakeCharPoly α =
      ((satakeMultiset α).map (fun t : ℂ ↦ Polynomial.X - Polynomial.C t)).prod := by
  simp [satakeCharPoly, satakeMultiset, Fin.prod_ofFn]

/-- Roots of `satakeCharPoly α` recover `satakeMultiset α` with multiplicity. -/
theorem roots_satakeCharPoly {n : ℕ} (α : Fin n → ℂˣ) :
    (satakeCharPoly α).roots = satakeMultiset α := by
  rw [satakeCharPoly_eq_multiset_prod, Polynomial.roots_multiset_prod_X_sub_C]

/-- Reciprocal local Euler polynomial $P_v(z, \alpha) = \prod_{j = 1}^n (1 - \alpha_j z)$. -/
def eulerReciprocal {n : ℕ} (α : Fin n → ℂˣ) (z : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - (α j : ℂ) * z)

/-- At $z = 0$, the reciprocal Euler polynomial evaluates to $1$. -/
@[scoped simp]
theorem eulerReciprocal_zero {n : ℕ} (α : Fin n → ℂˣ) :
    eulerReciprocal α 0 = 1 := by
  simp [eulerReciprocal]

/-- Unramified local Euler factor $L_v(s, \pi) = \prod_{j = 1}^n (1 - \alpha_j N(v)^{-s})^{-1}$. -/
noncomputable def localEulerFactor {n : ℕ} (normVal : ℝ) (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  (eulerReciprocal α ((normVal : ℂ) ^ (-s)))⁻¹

/-- Unfolding formula for `localEulerFactor`. -/
@[scoped simp]
theorem localEulerFactor_apply {n : ℕ} (normVal : ℝ) (α : Fin n → ℂˣ) (s : ℂ) :
    localEulerFactor normVal α s = (eulerReciprocal α ((normVal : ℂ) ^ (-s)))⁻¹ := rfl

/-- Contragredient Satake tuple $\tilde{\alpha} = (\alpha_1^{-1}, \dots, \alpha_n^{-1}) \in
(\mathbb{C}^\times)^n$. -/
def contragredientSatake {n : ℕ} (α : Fin n → ℂˣ) : Fin n → ℂˣ :=
  fun j ↦ (α j)⁻¹

/-- Double contragredient involution $\tilde{\tilde{\alpha}} = \alpha$. -/
@[scoped simp]
theorem contragredientSatake_involutive {n : ℕ} (α : Fin n → ℂˣ) :
    contragredientSatake (contragredientSatake α) = α := by
  ext j
  simp [contragredientSatake]

/-- Character twist $\chi \otimes \alpha = (\chi \alpha_1, \dots, \chi \alpha_n)$ of a Satake tuple
by a scalar unit $\chi \in \mathbb{C}^\times$. -/
def twistSatake {n : ℕ} (χ : ℂˣ) (α : Fin n → ℂˣ) : Fin n → ℂˣ :=
  fun j ↦ χ * α j

/-- Trace of a character-twisted Satake tuple: $a_{\pi \otimes \chi}(v) = \chi(v)\,a_\pi(v)$. -/
@[scoped simp]
theorem satakeTrace_twistSatake {n : ℕ} (χ : ℂˣ) (α : Fin n → ℂˣ) :
    satakeTrace (twistSatake χ α) = (χ : ℂ) * satakeTrace α := by
  simp [satakeTrace, twistSatake, Finset.mul_sum]

/-- Degree-$k$ power sum of a character-twisted Satake tuple:
$p_k(\chi \otimes \alpha) = \chi^k p_k(\alpha)$. -/
theorem satakePowerSum_twistSatake {n : ℕ} (χ : ℂˣ) (α : Fin n → ℂˣ) (k : ℕ) :
    satakePowerSum (twistSatake χ α) k = ((χ : ℂ) ^ k) * satakePowerSum α k := by
  unfold satakePowerSum twistSatake
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- A Satake parameter tuple $\alpha \in (\mathbb{C}^\times)^n$ is *tempered* (Ramanujan–Petersson)
if every Satake parameter lies on the unit circle $\|\alpha_j\| = 1$. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂˣ) : Prop :=
  ∀ j : Fin n, ‖(α j : ℂ)‖ = 1

/-- Definitional characterization of `IsTemperedSatake`. -/
@[scoped simp]
theorem isTemperedSatake_iff {n : ℕ} {α : Fin n → ℂˣ} :
    IsTemperedSatake α ↔ ∀ j : Fin n, ‖(α j : ℂ)‖ = 1 := Iff.rfl

/-- Every tempered Satake tuple satisfies the unitary trace bound $\|a_\pi(v)\| \le n$. -/
theorem IsTemperedSatake.norm_satakeTrace_le {n : ℕ} {α : Fin n → ℂˣ}
    (hα : IsTemperedSatake α) : ‖satakeTrace α‖ ≤ (n : ℝ) := by
  calc
    ‖satakeTrace α‖ ≤ ∑ j : Fin n, ‖(α j : ℂ)‖ := norm_sum_le Finset.univ _
    _ = ∑ j ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hα j
    _ = (n : ℝ) := by simp

/-- Contragredient stability of `IsTemperedSatake`. -/
theorem IsTemperedSatake.contragredient {n : ℕ} {α : Fin n → ℂˣ}
    (hα : IsTemperedSatake α) : IsTemperedSatake (contragredientSatake α) := by
  intro j
  simp [contragredientSatake, hα j]

/-- Twisting by a unit-modulus scalar preserves `IsTemperedSatake`. -/
theorem IsTemperedSatake.twist {n : ℕ} {χ : ℂˣ} (hχ : ‖(χ : ℂ)‖ = 1) {α : Fin n → ℂˣ}
    (hα : IsTemperedSatake α) : IsTemperedSatake (twistSatake χ α) := by
  intro j
  simp [twistSatake, hχ, hα j]

/-- For a tempered Satake parameter, $\alpha_j^{-1} = \overline{\alpha_j}$, so the contragredient
trace satisfies $a_{\tilde{\pi}}(v) = \overline{a_\pi(v)}$. -/
theorem IsTemperedSatake.trace_contragredient_conj {n : ℕ} {α : Fin n → ℂˣ}
    (hα : IsTemperedSatake α) :
    satakeTrace (contragredientSatake α) = conj (satakeTrace α) := by
  unfold satakeTrace contragredientSatake
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnsq : Complex.normSq (α j : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hα j, one_pow]
  have hmul : (α j : ℂ) * conj (α j : ℂ) = 1 := by
    rw [Complex.mul_conj, hnsq, Complex.ofReal_one]
  rw [Units.val_inv_eq_inv_val]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Non-vanishing of both the reciprocal Euler polynomial and the local Euler factor $L_v(s, \pi)$
for every tempered Satake tuple on the open half-plane $\mathrm{Re}(s) > 0$ when
$N(v) \ge 2$. -/
theorem IsTemperedSatake.eulerFactor_ne_zero {n : ℕ}
    {normVal : ℝ} (hN : 2 ≤ normVal) {α : Fin n → ℂˣ} (hα : IsTemperedSatake α)
    {s : ℂ} (hs : 0 < s.re) :
    eulerReciprocal α ((normVal : ℂ) ^ (-s)) ≠ 0 ∧
      localEulerFactor normVal α s ≠ 0 := by
  have hpos : 0 < normVal := lt_of_lt_of_le zero_lt_two hN
  have hone_lt : 1 < normVal := lt_of_lt_of_le one_lt_two hN
  have hc_ne : (normVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hnorm_cpow : ‖(normVal : ℂ) ^ (-s)‖ = normVal ^ (-s.re) := by
    rw [Complex.cpow_def_of_ne_zero hc_ne, ← Complex.ofReal_log (le_of_lt hpos),
      Complex.norm_exp]
    have hre : (((Real.log normVal : ℝ) : ℂ) * (-s)).re = Real.log normVal * (-s.re) := by
      simp
    rw [hre, ← Real.rpow_def_of_pos hpos (-s.re)]
  have hrpow_lt : normVal ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hone_lt (neg_lt_zero.mpr hs)
  have hrec_ne : eulerReciprocal α ((normVal : ℂ) ^ (-s)) ≠ 0 := by
    rw [eulerReciprocal, Finset.prod_ne_zero_iff]
    intro j _ hsub
    have heq : (α j : ℂ) * (normVal : ℂ) ^ (-s) = 1 :=
      sub_eq_zero.mp (by linear_combination -hsub)
    have hn1 : ‖(α j : ℂ) * (normVal : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, hα j, one_mul, hnorm_cpow] at hn1
    exact ne_of_lt hrpow_lt hn1
  exact ⟨hrec_ne, inv_ne_zero hrec_ne⟩

/-- Weyl-group $S_n$-orbit equivalence of Satake tuples: $\alpha_1 \sim_{S_n} \alpha_2$ if there
exists $\sigma \in S_n$ with $\alpha_1(\sigma(j)) = \alpha_2(j)$ for all $j \in \mathrm{Fin}\,n$. -/
def IsWeylEquivalent {n : ℕ} (α₁ α₂ : Fin n → ℂˣ) : Prop :=
  ∃ w : Equiv.Perm (Fin n), ∀ j : Fin n, α₁ (w j) = α₂ j

/-- Reflexivity of `IsWeylEquivalent`. -/
theorem IsWeylEquivalent.refl {n : ℕ} (α : Fin n → ℂˣ) : IsWeylEquivalent α α :=
  ⟨Equiv.refl (Fin n), fun _ ↦ rfl⟩

/-- Symmetry of `IsWeylEquivalent`. -/
theorem IsWeylEquivalent.symm {n : ℕ} {α₁ α₂ : Fin n → ℂˣ}
    (h : IsWeylEquivalent α₁ α₂) : IsWeylEquivalent α₂ α₁ := by
  rcases h with ⟨w, hw⟩
  refine ⟨w.symm, fun j ↦ ?_⟩
  simpa using (hw (w.symm j)).symm

/-- Transitivity of `IsWeylEquivalent`. -/
theorem IsWeylEquivalent.trans {n : ℕ} {α₁ α₂ α₃ : Fin n → ℂˣ}
    (h₁₂ : IsWeylEquivalent α₁ α₂) (h₂₃ : IsWeylEquivalent α₂ α₃) :
    IsWeylEquivalent α₁ α₃ := by
  rcases h₁₂ with ⟨w₁, hw₁⟩
  rcases h₂₃ with ⟨w₂, hw₂⟩
  exact ⟨w₂.trans w₁, fun j ↦ (hw₁ (w₂ j)).trans (hw₂ j)⟩

/-- Weyl-equivalent Satake tuples have equal traces $a_{\pi_1}(v) = a_{\pi_2}(v)$. -/
theorem IsWeylEquivalent.satakeTrace_eq {n : ℕ} {α₁ α₂ : Fin n → ℂˣ}
    (h : IsWeylEquivalent α₁ α₂) : satakeTrace α₁ = satakeTrace α₂ := by
  rcases h with ⟨w, hw⟩
  unfold satakeTrace
  rw [← Equiv.sum_comp w (fun j ↦ (α₁ j : ℂ))]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg Units.val (hw j)

/-- Weyl-equivalent Satake tuples have equal degree-$k$ power sums for all $k \in \mathbb{N}$. -/
theorem IsWeylEquivalent.satakePowerSum_eq {n : ℕ} {α₁ α₂ : Fin n → ℂˣ}
    (h : IsWeylEquivalent α₁ α₂) (k : ℕ) : satakePowerSum α₁ k = satakePowerSum α₂ k := by
  rcases h with ⟨w, hw⟩
  unfold satakePowerSum
  rw [← Equiv.sum_comp w (fun j ↦ ((α₁ j : ℂ)) ^ k)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hw j]

/-- Weyl-equivalent Satake tuples have equal reciprocal Euler polynomials and (for $N_v \ge 2$,
tempered $\alpha_1$, and $\mathrm{Re}(s) > 0$, where $P_v(N_v^{-s}, \alpha_i) \ne 0$) equal
non-vanishing local Euler factors. -/
theorem IsWeylEquivalent.eulerFactor_eq {n : ℕ}
    {α₁ α₂ : Fin n → ℂˣ} (h : IsWeylEquivalent α₁ α₂)
    {normVal : ℝ} (hN : 2 ≤ normVal) (hα₁ : IsTemperedSatake α₁)
    (z : ℂ) {s : ℂ} (hs : 0 < s.re) :
    eulerReciprocal α₁ z = eulerReciprocal α₂ z ∧
      localEulerFactor normVal α₁ s ≠ 0 ∧
      localEulerFactor normVal α₁ s = localEulerFactor normVal α₂ s := by
  rcases h with ⟨w, hw⟩
  have hrec : ∀ u : ℂ, eulerReciprocal α₁ u = eulerReciprocal α₂ u := fun u ↦ by
    unfold eulerReciprocal
    rw [← Equiv.prod_comp w (fun j ↦ 1 - (α₁ j : ℂ) * u)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hw j]
  exact ⟨hrec z, (hα₁.eulerFactor_ne_zero hN hs).2, by simp [localEulerFactor, hrec]⟩

private theorem perm_of_univ_val_map_eq :
    ∀ {n : ℕ} {β : Type*} {f g : Fin n → β},
      (Finset.univ : Finset (Fin n)).val.map f =
        (Finset.univ : Finset (Fin n)).val.map g →
      ∃ w : Equiv.Perm (Fin n), ∀ j : Fin n, f (w j) = g j
  | 0, _, _, _, _ => ⟨Equiv.refl (Fin 0), fun j ↦ Fin.elim0 j⟩
  | n + 1, β, f, g, hmap => by
    classical
    have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
        (0 : Fin (n + 1)) ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ :=
      congrArg Finset.val (Fin.univ_succ n)
    have hmem_g0 : g 0 ∈ (Finset.univ : Finset (Fin (n + 1))).val.map f := by
      rw [hmap, Multiset.mem_map]
      exact ⟨0, Finset.mem_def.mp (Finset.mem_univ (0 : Fin (n + 1))), rfl⟩
    rcases Multiset.mem_map.mp hmem_g0 with ⟨i, _, hfi⟩
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let f' : Fin (n + 1) → β := fun j ↦ f (sw j)
    have hf'_map : (Finset.univ : Finset (Fin (n + 1))).val.map f' =
        (Finset.univ : Finset (Fin (n + 1))).val.map f := by
      have himg : (Finset.univ : Finset (Fin (n + 1))).val.map sw =
          (Finset.univ : Finset (Fin (n + 1))).val :=
        congrArg Finset.val (Finset.map_univ_equiv sw)
      calc
        (Finset.univ : Finset (Fin (n + 1))).val.map f' =
            ((Finset.univ : Finset (Fin (n + 1))).val.map sw).map f := by
          rw [Multiset.map_map]
          rfl
        _ = (Finset.univ : Finset (Fin (n + 1))).val.map f := by rw [himg]
    have hf'0 : f' 0 = g 0 := by
      dsimp [f', sw]
      rw [Equiv.swap_apply_left, hfi]
    have hcons : (Finset.univ : Finset (Fin (n + 1))).val.map f' =
        (Finset.univ : Finset (Fin (n + 1))).val.map g := hf'_map.trans hmap
    rw [huniv, Multiset.map_cons, Multiset.map_cons, Multiset.map_map, Multiset.map_map,
      hf'0, Multiset.cons_inj_right] at hcons
    rcases perm_of_univ_val_map_eq hcons with ⟨w₀, hw₀⟩
    let liftW : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun j : Fin n ↦ (w₀ j).succ)
        invFun := Fin.cases 0 (fun j : Fin n ↦ (w₀.symm j).succ)
        left_inv := fun x ↦ Fin.cases rfl (fun j ↦ by simp) x
        right_inv := fun x ↦ Fin.cases rfl (fun j ↦ by simp) x }
    refine ⟨liftW.trans sw, fun x ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) x
    · simp only [Equiv.trans_apply, liftW]
      exact hf'0
    · simpa [liftW, f', Function.comp_apply] using hw₀ j

/-- Two Satake tuples are Weyl-equivalent if and only if their unordered Satake multisets in
$\mathbb{C}$ are equal. -/
theorem isWeylEquivalent_iff_satakeMultiset_eq {n : ℕ} (α₁ α₂ : Fin n → ℂˣ) :
    IsWeylEquivalent α₁ α₂ ↔ satakeMultiset α₁ = satakeMultiset α₂ := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    unfold satakeMultiset
    have himg : (Finset.univ : Finset (Fin n)).val.map w = (Finset.univ : Finset (Fin n)).val :=
      congrArg Finset.val (Finset.map_univ_equiv w)
    calc
      (Finset.univ : Finset (Fin n)).val.map (fun j ↦ (α₁ j : ℂ)) =
          ((Finset.univ : Finset (Fin n)).val.map w).map (fun j ↦ (α₁ j : ℂ)) := by rw [himg]
      _ = (Finset.univ : Finset (Fin n)).val.map (fun j ↦ (α₁ (w j) : ℂ)) := by
        rw [Multiset.map_map]
        rfl
      _ = (Finset.univ : Finset (Fin n)).val.map (fun j ↦ (α₂ j : ℂ)) := by
        congr 1
        funext j
        rw [hw j]
  · intro hms
    rcases perm_of_univ_val_map_eq hms with ⟨w, hw⟩
    exact ⟨w, fun j ↦ Units.ext (hw j)⟩

/-- Agreement of power sums $M_1(k) = M_2(k)$ for $1 \le k \le n$ implies agreement of all Newton
coefficients `TauCeti.newtonCoeff M k` for $0 \le k \le n$ and equality of
`TauCeti.newtonPolynomial M n`. -/
theorem newtonCoeff_and_poly_eq_of_powerSum_eq_Icc {M₁ M₂ : ℕ → ℂ} {n : ℕ}
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ n → M₁ k = M₂ k) :
    (∀ k : ℕ, k ≤ n → TauCeti.newtonCoeff M₁ k = TauCeti.newtonCoeff M₂ k) ∧
      TauCeti.newtonPolynomial M₁ n = TauCeti.newtonPolynomial M₂ n := by
  have hcoeff : ∀ k : ℕ, k ≤ n → TauCeti.newtonCoeff M₁ k = TauCeti.newtonCoeff M₂ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkn
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [TauCeti.newtonCoeff_of_ne_zero M₁ hk0, TauCeti.newtonCoeff_of_ne_zero M₂ hk0]
        congr 2
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rcases Finset.mem_filter.mp ha with ⟨hanti, hlt⟩
        have hsum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp hanti
        rw [ih a.1 hlt (by omega), hM a.2 (by omega) (by omega)]
  refine ⟨hcoeff, ?_⟩
  rw [TauCeti.newtonPolynomial_eq_monicOfCoeff, TauCeti.newtonPolynomial_eq_monicOfCoeff]
  congr 1
  funext i
  rw [hcoeff (n - i.1) (Nat.sub_le n i.1)]

/-- **Newton–Girard Satake Recovery Theorem**: for any rank $n$, two unramified Satake tuples
$\alpha_1, \alpha_2 \in (\mathbb{C}^\times)^n$ are Weyl-orbit equivalent ($\alpha_1 \sim_{S_n}
\alpha_2$) if and only if their power sums $p_k(\alpha_1) = p_k(\alpha_2)$ agree for all
$1 \le k \le n$. -/
theorem isWeylEquivalent_iff_powerSum_eq {n : ℕ} (α₁ α₂ : Fin n → ℂˣ) :
    IsWeylEquivalent α₁ α₂ ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → satakePowerSum α₁ k = satakePowerSum α₂ k := by
  constructor
  · exact fun h k _ _ ↦ h.satakePowerSum_eq k
  · intro hp
    rw [isWeylEquivalent_iff_satakeMultiset_eq]
    have hpoly := (newtonCoeff_and_poly_eq_of_powerSum_eq_Icc hp).2
    have hfn₁ : (fun j : ℕ ↦ ((satakeMultiset α₁).map (· ^ j)).sum) = satakePowerSum α₁ :=
      funext (sum_map_pow_satakeMultiset α₁)
    have hfn₂ : (fun j : ℕ ↦ ((satakeMultiset α₂).map (· ^ j)).sum) = satakePowerSum α₂ :=
      funext (sum_map_pow_satakeMultiset α₂)
    have hr₁ := TauCeti.roots_newtonPolynomial_sum_map_pow (satakeMultiset α₁)
    have hr₂ := TauCeti.roots_newtonPolynomial_sum_map_pow (satakeMultiset α₂)
    rw [card_satakeMultiset, hfn₁] at hr₁
    rw [card_satakeMultiset, hfn₂] at hr₂
    rw [← hr₁, ← hr₂, hpoly]

/-- Characterization of Weyl-orbit equivalence via equality of Satake characteristic polynomials. -/
theorem isWeylEquivalent_iff_satakeCharPoly_eq {n : ℕ} (α₁ α₂ : Fin n → ℂˣ) :
    IsWeylEquivalent α₁ α₂ ↔ satakeCharPoly α₁ = satakeCharPoly α₂ := by
  rw [isWeylEquivalent_iff_satakeMultiset_eq]
  constructor
  · intro hms
    rw [satakeCharPoly_eq_multiset_prod, satakeCharPoly_eq_multiset_prod, hms]
  · intro hpoly
    rw [← roots_satakeCharPoly α₁, ← roots_satakeCharPoly α₂, hpoly]

end SatakeParametersAndNewtonRecovery

/-! ### 2. Automorphic Satake Families and Ramakrishnan's Strong Multiplicity One Theorem -/

section RamakrishnanStrongMultiplicityOne

/-- Weighted Cauchy–Schwarz inequality on partial Dirichlet series:
$\bigl(\sum_{v \in T} f(v) N(v)^{-\sigma}\bigr)^2 \le \bigl(\sum_{v \in T} N(v)^{-\sigma}\bigr)
\bigl(\sum_{v \in T} f(v)^2 N(v)^{-\sigma}\bigr)$. -/
theorem weightedPlaceSum_sq_le_mul_sq {V : Type*} {norm : V → ℝ}
    (hN : IsAdmissiblePlaceNorm norm) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v) {σ : ℝ}
    (hsum₁ : Summable (dirichletWeight norm σ))
    (hsum₂ : Summable (fun v : V ↦ (f v) ^ 2 * dirichletWeight norm σ v)) (T : Set V) :
    (weightedPlaceSum norm f T σ) ^ 2 ≤
      partialDirichletSum norm T σ * weightedPlaceSum norm (fun v ↦ (f v) ^ 2) T σ := by
  let A : V → ℝ := T.indicator (fun v ↦ Real.sqrt (dirichletWeight norm σ v))
  let B : V → ℝ := T.indicator (fun v ↦ f v * Real.sqrt (dirichletWeight norm σ v))
  have hAsq : ∀ v : V, (A v) ^ 2 = T.indicator (dirichletWeight norm σ) v := fun v ↦ by
    by_cases hv : v ∈ T
    · simp [A, hv, Real.sq_sqrt (dirichletWeight_nonneg hN σ v)]
    · simp [A, hv]
  have hBsq : ∀ v : V,
      (B v) ^ 2 = T.indicator (fun w ↦ (f w) ^ 2 * dirichletWeight norm σ w) v := fun v ↦ by
    by_cases hv : v ∈ T
    · simp [B, hv, mul_pow, Real.sq_sqrt (dirichletWeight_nonneg hN σ v)]
    · simp [B, hv]
  have hAB : ∀ v : V,
      A v * B v = T.indicator (fun w ↦ f w * dirichletWeight norm σ w) v := fun v ↦ by
    by_cases hv : v ∈ T
    · simp only [A, B, Set.indicator_of_mem hv]
      rw [mul_left_comm, Real.mul_self_sqrt (dirichletWeight_nonneg hN σ v), mul_comm]
    · simp [A, B, hv]
  have hsA : Summable (fun v ↦ (A v) ^ 2) :=
    (summable_indicator_dirichletWeight hN hsum₁ T).congr fun v ↦ (hAsq v).symm
  have hsB : Summable (fun v ↦ (B v) ^ 2) :=
    (summable_indicator_weighted hN
      (hsum₂.congr fun v ↦
        congrArg (· * dirichletWeight norm σ v) (abs_of_nonneg (sq_nonneg (f v))).symm) T).congr
      fun v ↦ (hBsq v).symm
  let R : ℝ := (∑' v : V, (A v) ^ 2) * (∑' v : V, (B v) ^ 2)
  have hR_nn : 0 ≤ R :=
    mul_nonneg (tsum_nonneg fun v ↦ sq_nonneg (A v)) (tsum_nonneg fun v ↦ sq_nonneg (B v))
  have hfin : ∀ u : Finset V, ∑ v ∈ u, A v * B v ≤ Real.sqrt R := fun u ↦
    Real.le_sqrt_of_sq_le (le_trans (Finset.sum_mul_sq_le_sq_mul_sq u A B)
      (mul_le_mul (hsA.sum_le_tsum u fun v _ ↦ sq_nonneg (A v))
        (hsB.sum_le_tsum u fun v _ ↦ sq_nonneg (B v))
        (Finset.sum_nonneg fun v _ ↦ sq_nonneg (B v))
        (tsum_nonneg fun v ↦ sq_nonneg (A v))))
  have hAB_nn : ∀ v : V, 0 ≤ A v * B v := fun v ↦ by
    rw [hAB v]
    by_cases hv : v ∈ T
    · simp [hv, mul_nonneg (hf v) (dirichletWeight_nonneg hN σ v)]
    · simp [hv]
  have hsq := pow_le_pow_left₀ (tsum_nonneg hAB_nn) (Real.tsum_le_of_sum_le hAB_nn hfin) 2
  rw [Real.sq_sqrt hR_nn] at hsq
  dsimp only [R] at hsq
  rwa [tsum_congr hAB,
    (tsum_congr hAsq).trans (partialDirichletSum_eq_tsum norm T σ).symm,
    tsum_congr hBsq] at hsq

/-- Fourth-moment logarithmic bound $\sum_{v \in V} |a_1(v) - a_2(v)|^4 N(v)^{-\sigma} \le B_4
\log(1 / (\sigma - 1)) + O(1)$. -/
def HasFourthMomentLogBound {V : Type*}
    (norm : V → ℝ) (B₄ : ℝ) (a₁ a₂ : V → ℂ) : Prop :=
  0 ≤ B₄ ∧
    (∀ σ : ℝ, 1 < σ →
      Summable (fun v : V ↦ (traceDiffSq a₁ a₂ v) ^ 2 * dirichletWeight norm σ v)) ∧
    ∃ C₄ : ℝ, ∀ σ : ℝ, 1 < σ → σ < 2 →
      weightedPlaceSum norm (fun v ↦ (traceDiffSq a₁ a₂ v) ^ 2) Set.univ σ ≤
        B₄ * poleLog σ + C₄

/-- **Fourth-Moment Cauchy–Schwarz Sparse-Place Isolation (Without Full Ramanujan)**: if both
self-sums have simple poles, the cross-sum is bounded above, the fourth-moment discrepancy sum
satisfies $\sum_v |a_1(v) - a_2(v)|^4 N(v)^{-\sigma} \le B_4 \log(1 / (\sigma - 1)) + O(1)$ with
$B_4 > 0$, and $\overline{\delta}(T) < 4 / B_4$, then infinitely many places $v \notin T$ satisfy
$a_1(v) \ne a_2(v)$. -/
theorem infinite_discrepancy_of_fourthMoment_lt {V : Type*} {norm : V → ℝ}
    (hconv : IsConvergentPlaceNorm norm) {B₄ : ℝ} (hB₄ : 0 < B₄) {a₁ a₂ : V → ℂ}
    (hp₁ : HasSimpleSelfPole norm a₁) (hp₂ : HasSimpleSelfPole norm a₂)
    (hcross : HasBoundedCrossSum norm a₁ a₂) (hmom : HasFourthMomentLogBound norm B₄ a₁ a₂)
    {T : Set V} (hT : upperDirichletDensity norm T < ((4 / B₄ : ℝ) : EReal)) :
    (discrepancySet a₁ a₂ \ T).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  rcases (upperDirichletDensity_lt_coe_iff hconv.1 T (4 / B₄)).mp hT with ⟨c, hc_lt, hev_T⟩
  rcases exists_univ_discrepancySum_ge_two_poleLog hconv.1 hp₁ hp₂ hcross with ⟨K, hK⟩
  rcases hmom.2.2 with ⟨C₄, hC₄⟩
  let c' : ℝ := max c 0
  have hc'_nn : 0 ≤ c' := le_max_right c 0
  have hprod_lt : c' * B₄ < 4 := (lt_div_iff₀ hB₄).mp (max_lt hc_lt (div_pos (by norm_num) hB₄))
  let r : ℝ := Real.sqrt ((c' * B₄ + 4) / 2)
  have hr_lt_two : r < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by linarith)
  have hgap : 0 < (4 - c' * B₄) / 2 := by linarith
  let F : Finset V := hfin.toFinset
  let M_fin : ℝ := ∑ v ∈ F, traceDiffSq a₁ a₂ v
  have hev₄ : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      c' * (|C₄| / poleLog σ) ≤ (4 - c' * B₄) / 2 := by
    by_cases hc0 : c' = 0
    · filter_upwards with σ₀
      rw [hc0]
      norm_num
    · have hc'_pos : 0 < c' := lt_of_le_of_ne hc'_nn (Ne.symm hc0)
      filter_upwards [(tendsto_const_div_poleLog_nhdsWithin_one |C₄|).eventually
        (Iio_mem_nhds (div_pos hgap hc'_pos))] with σ hσ_raw
      linarith [(lt_div_iff₀ hc'_pos).mp hσ_raw]
  have hev_tail : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      K / poleLog σ < (2 - r) / 2 ∧ M_fin / poleLog σ < (2 - r) / 2 :=
    ((tendsto_const_div_poleLog_nhdsWithin_one K).eventually (Iio_mem_nhds (by linarith))).and
      ((tendsto_const_div_poleLog_nhdsWithin_one M_fin).eventually (Iio_mem_nhds (by linarith)))
  rcases ((hev_T.and hev₄).and (hev_tail.and Ioo_one_two_mem_nhdsGT_one)).exists with
    ⟨σ, ⟨⟨hσT, hσ₄⟩, ⟨⟨hσK, hσF⟩, hσ⟩⟩⟩
  have hp_pos : 0 < poleLog σ := poleLog_pos hσ.1 hσ.2
  have hcs_T : (traceDiscrepancySum norm a₁ a₂ T σ) ^ 2 ≤
      partialDirichletSum norm T σ *
        weightedPlaceSum norm (fun v ↦ (traceDiffSq a₁ a₂ v) ^ 2) Set.univ σ :=
    le_trans (weightedPlaceSum_sq_le_mul_sq hconv.1 (traceDiffSq_nonneg a₁ a₂)
      (hconv.2 σ hσ.1) (hmom.2.1 σ hσ.1) T)
      (mul_le_mul_of_nonneg_left
        (weightedPlaceSum_mono_set hconv.1 (fun _ ↦ sq_nonneg _) (hmom.2.1 σ hσ.1)
          (Set.subset_univ T))
        (partialDirichletSum_nonneg hconv.1 T σ))
  have hT_le_c' : partialDirichletSum norm T σ ≤ c' * poleLog σ :=
    le_trans hσT (mul_le_mul_of_nonneg_right (le_max_left c 0) (le_of_lt hp_pos))
  have hmom_le : weightedPlaceSum norm (fun v ↦ (traceDiffSq a₁ a₂ v) ^ 2) Set.univ σ ≤
      (B₄ + |C₄| / poleLog σ) * poleLog σ := by
    calc
      weightedPlaceSum norm (fun v ↦ (traceDiffSq a₁ a₂ v) ^ 2) Set.univ σ ≤
          B₄ * poleLog σ + |C₄| := by linarith [hC₄ σ hσ.1 hσ.2, le_abs_self C₄]
      _ = (B₄ + |C₄| / poleLog σ) * poleLog σ := by
        rw [add_mul, div_mul_cancel₀ |C₄| (ne_of_gt hp_pos)]
  have hsq_le : (traceDiscrepancySum norm a₁ a₂ T σ) ^ 2 ≤ (r * poleLog σ) ^ 2 := by
    calc
      (traceDiscrepancySum norm a₁ a₂ T σ) ^ 2 ≤
          (c' * poleLog σ) * ((B₄ + |C₄| / poleLog σ) * poleLog σ) :=
        le_trans hcs_T (mul_le_mul hT_le_c' hmom_le
          (weightedPlaceSum_nonneg hconv.1 (fun _ ↦ sq_nonneg _) Set.univ σ)
          (mul_nonneg hc'_nn (le_of_lt hp_pos)))
      _ = (c' * B₄ + c' * (|C₄| / poleLog σ)) * (poleLog σ) ^ 2 := by ring
      _ ≤ ((c' * B₄ + 4) / 2) * (poleLog σ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (r * poleLog σ) ^ 2 := by
        dsimp [r]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hT_bound : traceDiscrepancySum norm a₁ a₂ T σ ≤ r * poleLog σ :=
    (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hp_pos))).2
  have hcompl_le : traceDiscrepancySum norm a₁ a₂ Tᶜ σ ≤ M_fin := by
    rw [traceDiscrepancySum_compl_eq_diff]
    refine weightedPlaceSum_le_sum_of_support_subset norm (discrepancySet a₁ a₂ \ T) F
      (fun v hv ↦ ?_) fun v _ ↦ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_contra hnot
      exact hv (Set.indicator_of_notMem hnot _)
    · by_cases hv : v ∈ discrepancySet a₁ a₂ \ T
      · simp only [Set.indicator_of_mem hv]
        have hw0 : dirichletWeight norm σ v ≤ (2 : ℝ) ^ (-σ) :=
          dirichletWeight_le_two_rpow_neg hconv.1 (by linarith [hσ.1]) v
        have hw1 : dirichletWeight norm σ v ≤ 1 :=
          le_trans hw0 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [hσ.1]))
        simpa using mul_le_mul_of_nonneg_left hw1 (traceDiffSq_nonneg a₁ a₂ v)
      · simp only [Set.indicator_of_notMem hv]
        exact traceDiffSq_nonneg a₁ a₂ v
  have hsplit : traceDiscrepancySum norm a₁ a₂ T σ + traceDiscrepancySum norm a₁ a₂ Tᶜ σ =
      traceDiscrepancySum norm a₁ a₂ Set.univ σ :=
    weightedPlaceSum_add_compl hconv.1
      ((summable_traceDiffSq_of_selfPoles hconv.1 hp₁ hp₂ hσ.1).congr fun v ↦
        congrArg (· * dirichletWeight norm σ v) (abs_of_nonneg (traceDiffSq_nonneg a₁ a₂ v)).symm) T
  linarith [(div_lt_iff₀ hp_pos).mp hσK, (div_lt_iff₀ hp_pos).mp hσF, hK σ hσ.1 hσ.2]

/-- Pure-data carrier representing a global family of automorphic representations $R$ of
$\mathrm{GL}_n(\mathbb{A}_F)$ equipped with an injection of unramified finite places $V \to P$
into the set $P$ of all places, place norms $V \to \mathbb{R}$, local isomorphism classes across
all places $P \to L$, and unramified Satake parameters $V \to (\mathbb{C}^\times)^n$. -/
structure SatakeGlobalFamily (R P V L : Type*) (n : ℕ) where
  /-- Injection of unramified finite places $V$ into the set $P$ of all places of $F$. -/
  embedPlace : V → P
  /-- Absolute place norm $N : V \to \mathbb{R}$ on unramified finite places. -/
  placeNorm : V → ℝ
  /-- Local representation isomorphism class $\pi \mapsto (w \mapsto \pi_w)$ on all places $P$. -/
  localClass : R → P → L
  /-- Unramified Satake parameter tuple $\pi \mapsto (v \mapsto \alpha_\pi(v))$ on $V$. -/
  satakeAt : R → V → Fin n → ℂˣ

/-- Extensionality for `SatakeGlobalFamily`. -/
@[scoped ext]
theorem SatakeGlobalFamily.ext {R P V L : Type*} {n : ℕ}
    {F₁ F₂ : SatakeGlobalFamily R P V L n}
    (he : F₁.embedPlace = F₂.embedPlace) (hp : F₁.placeNorm = F₂.placeNorm)
    (hl : F₁.localClass = F₂.localClass) (hs : F₁.satakeAt = F₂.satakeAt) : F₁ = F₂ := by
  cases F₁
  cases F₂
  subst he hp hl hs
  rfl

/-- Unramified trace function $v \mapsto a_\pi(v) = \sum_{j = 1}^n \alpha_{\pi, j}(v)$ of a member
$\pi \in R$ in a `SatakeGlobalFamily`. -/
def familyTrace {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) (π : R) (v : V) : ℂ :=
  satakeTrace (F.satakeAt π v)

/-- Unfolding formula for `familyTrace`. -/
@[scoped simp]
theorem familyTrace_apply {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) (π : R) (v : V) :
    familyTrace F π v = satakeTrace (F.satakeAt π v) := rfl

/-- Temperedness predicate on a `SatakeGlobalFamily`: `F.placeNorm` is convergent for $\sigma > 1$
and every unramified Satake tuple is tempered ($\|\alpha_{\pi, j}(v)\| = 1$). -/
def IsTemperedFamily {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) : Prop :=
  IsConvergentPlaceNorm F.placeNorm ∧ ∀ (π : R) (v : V), IsTemperedSatake (F.satakeAt π v)

/-- Luo–Rudnick–Sarnak trace-boundedness predicate on a `SatakeGlobalFamily`. -/
def IsLrsBoundedFamily {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) : Prop :=
  IsConvergentPlaceNorm F.placeNorm ∧
    ∀ π : R, IsExponentBoundedTrace F.placeNorm n (lrsExponent n) (familyTrace F π)

/-- Local Satake compatibility at unramified places: `embedPlace` is injective and two members have
equal local isomorphism class at `embedPlace v` iff their Satake tuples at $v$ are
Weyl-equivalent. -/
def IsSatakeCompatible {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) : Prop :=
  Function.Injective F.embedPlace ∧
    ∀ (π₁ π₂ : R) (v : V),
      F.localClass π₁ (F.embedPlace v) = F.localClass π₂ (F.embedPlace v) ↔
        IsWeylEquivalent (F.satakeAt π₁ v) (F.satakeAt π₂ v)

/-- Jacquet–Shalika Rankin–Selberg simple-pole and orthogonality dichotomy on $R$: every $\pi \in
R$ has a simple self-Rankin–Selberg pole at $s = 1$, and any two distinct $\pi_1 \ne \pi_2$ in $R$
have bounded cross-Rankin–Selberg Dirichlet sum as $\sigma \to 1^+$. -/
def IsRankinSelbergDichotomy {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) : Prop :=
  (∀ π : R, HasSimpleSelfPole F.placeNorm (familyTrace F π)) ∧
    ∀ π₁ π₂ : R, π₁ ≠ π₂ →
      HasBoundedCrossSum F.placeNorm (familyTrace F π₁) (familyTrace F π₂)

/-- Fourth-moment Rankin–Selberg logarithmic bound with constant $8 n^2$ across distinct pairs in
$R$, enabling sparse-set Strong Multiplicity One without temperedness assumptions. -/
def HasFourthMomentFamilyBound {R P V L : Type*} {n : ℕ}
    (F : SatakeGlobalFamily R P V L n) : Prop :=
  ∀ π₁ π₂ : R, π₁ ≠ π₂ →
    HasFourthMomentLogBound F.placeNorm (8 * (n : ℝ) ^ 2)
      (familyTrace F π₁) (familyTrace F π₂)

/-- Every `IsTemperedFamily` satisfies `IsUnitarilyBoundedTrace n` on every member's trace. -/
theorem IsTemperedFamily.isUnitarilyBoundedTrace {R P V L : Type*} {n : ℕ}
    {F : SatakeGlobalFamily R P V L n} (hF : IsTemperedFamily F) (π : R) :
    IsUnitarilyBoundedTrace n (familyTrace F π) :=
  fun v ↦ (hF.2 π v).norm_satakeTrace_le

/-- Every `IsTemperedFamily` of rank $n \ge 2$ automatically satisfies `IsLrsBoundedFamily`. -/
theorem IsTemperedFamily.to_isLrsBoundedFamily {R P V L : Type*} {n : ℕ} (hn : 2 ≤ n)
    {F : SatakeGlobalFamily R P V L n} (hF : IsTemperedFamily F) :
    IsLrsBoundedFamily F :=
  ⟨hF.1, fun π ↦ (hF.isUnitarilyBoundedTrace π).isExponentBounded hF.1.1
    (le_of_lt (lrsExponent_pos hn))⟩

/-- Every `IsTemperedFamily` paired with `IsRankinSelbergDichotomy` satisfies the fourth-moment
logarithmic bound `HasFourthMomentLogBound F.placeNorm (16 * (n : ℝ) ^ 2)` across all pairs
$\pi_1, \pi_2 \in R$, combining $|a_1 - a_2|^4 \le 8(|a_1|^4 + |a_2|^4)$ with $|a_i|^4 \le
n^2 |a_i|^2$. -/
theorem IsTemperedFamily.fourthMoment_sixteen_sq {R P V L : Type*} {n : ℕ}
    {F : SatakeGlobalFamily R P V L n} (hF : IsTemperedFamily F)
    (hRS : IsRankinSelbergDichotomy F) (π₁ π₂ : R) :
    HasFourthMomentLogBound F.placeNorm (16 * (n : ℝ) ^ 2)
      (familyTrace F π₁) (familyTrace F π₂) := by
  rcases (hRS.1 π₁).2 with ⟨C₁, hC₁⟩
  rcases (hRS.1 π₂).2 with ⟨C₂, hC₂⟩
  have hpt : ∀ v : V,
      (traceDiffSq (familyTrace F π₁) (familyTrace F π₂) v) ^ 2 ≤
        8 * (n : ℝ) ^ 2 *
          (Complex.normSq (familyTrace F π₁ v) + Complex.normSq (familyTrace F π₂ v)) := by
    intro v
    have h8 := traceDiffSq_sq_le_eight_mul_add (familyTrace F π₁) (familyTrace F π₂) v
    have hb₁ : (Complex.normSq (familyTrace F π₁ v)) ^ 2 ≤
        (n : ℝ) ^ 2 * Complex.normSq (familyTrace F π₁ v) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((hF.isUnitarilyBoundedTrace π₁).normSq_le v)
        (Complex.normSq_nonneg _)
    have hb₂ : (Complex.normSq (familyTrace F π₂ v)) ^ 2 ≤
        (n : ℝ) ^ 2 * Complex.normSq (familyTrace F π₂ v) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((hF.isUnitarilyBoundedTrace π₂).normSq_le v)
        (Complex.normSq_nonneg _)
    linarith
  have hsum₄ : ∀ σ : ℝ, 1 < σ →
      Summable (fun v : V ↦
        (traceDiffSq (familyTrace F π₁) (familyTrace F π₂) v) ^ 2 *
          dirichletWeight F.placeNorm σ v) := by
    intro σ hσ
    have hdom := (((hRS.1 π₁).1 σ hσ).add ((hRS.1 π₂).1 σ hσ)).mul_left (8 * (n : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le
      (fun v ↦ mul_nonneg (sq_nonneg _) (dirichletWeight_nonneg hF.1.1 σ v))
      (fun v ↦ ?_) hdom
    calc
      (traceDiffSq (familyTrace F π₁) (familyTrace F π₂) v) ^ 2 *
          dirichletWeight F.placeNorm σ v ≤
        8 * (n : ℝ) ^ 2 *
          (Complex.normSq (familyTrace F π₁ v) + Complex.normSq (familyTrace F π₂ v)) *
          dirichletWeight F.placeNorm σ v :=
        mul_le_mul_of_nonneg_right (hpt v) (dirichletWeight_nonneg hF.1.1 σ v)
      _ = 8 * (n : ℝ) ^ 2 *
            (Complex.normSq (familyTrace F π₁ v) * dirichletWeight F.placeNorm σ v +
              Complex.normSq (familyTrace F π₂ v) * dirichletWeight F.placeNorm σ v) := by ring
  refine ⟨by positivity, hsum₄, 8 * (n : ℝ) ^ 2 * (C₁ + C₂), fun σ hσ₁ hσ₂ ↦ ?_⟩
  have hs₁ := (hRS.1 π₁).1 σ hσ₁
  have hs₂ := (hRS.1 π₂).1 σ hσ₁
  have hdom := (hs₁.add hs₂).mul_left (8 * (n : ℝ) ^ 2)
  have htsum_le : weightedPlaceSum F.placeNorm
      (fun v ↦ (traceDiffSq (familyTrace F π₁) (familyTrace F π₂) v) ^ 2) Set.univ σ ≤
      8 * (n : ℝ) ^ 2 *
        (weightedPlaceSum F.placeNorm (fun v ↦ Complex.normSq (familyTrace F π₁ v)) Set.univ σ +
          weightedPlaceSum F.placeNorm
            (fun v ↦ Complex.normSq (familyTrace F π₂ v)) Set.univ σ) := by
    rw [weightedPlaceSum_apply, weightedPlaceSum_apply, weightedPlaceSum_apply]
    simp only [Set.indicator_univ]
    rw [← hs₁.tsum_add hs₂, ← tsum_mul_left]
    refine (hsum₄ σ hσ₁).tsum_le_tsum (fun v ↦ ?_) hdom
    calc
      (traceDiffSq (familyTrace F π₁) (familyTrace F π₂) v) ^ 2 *
          dirichletWeight F.placeNorm σ v ≤
        8 * (n : ℝ) ^ 2 *
          (Complex.normSq (familyTrace F π₁ v) + Complex.normSq (familyTrace F π₂ v)) *
          dirichletWeight F.placeNorm σ v :=
        mul_le_mul_of_nonneg_right (hpt v) (dirichletWeight_nonneg hF.1.1 σ v)
      _ = 8 * (n : ℝ) ^ 2 *
            (Complex.normSq (familyTrace F π₁ v) * dirichletWeight F.placeNorm σ v +
              Complex.normSq (familyTrace F π₂ v) * dirichletWeight F.placeNorm σ v) := by ring
  have hb₁ : weightedPlaceSum F.placeNorm
      (fun v ↦ Complex.normSq (familyTrace F π₁ v)) Set.univ σ ≤ poleLog σ + C₁ := by
    linarith [(abs_le.mp (hC₁ σ hσ₁ hσ₂)).2]
  have hb₂ : weightedPlaceSum F.placeNorm
      (fun v ↦ Complex.normSq (familyTrace F π₂ v)) Set.univ σ ≤ poleLog σ + C₂ := by
    linarith [(abs_le.mp (hC₂ σ hσ₁ hσ₂)).2]
  have hmul_b : 8 * (n : ℝ) ^ 2 *
      (weightedPlaceSum F.placeNorm (fun v ↦ Complex.normSq (familyTrace F π₁ v)) Set.univ σ +
        weightedPlaceSum F.placeNorm (fun v ↦ Complex.normSq (familyTrace F π₂ v)) Set.univ σ) ≤
      8 * (n : ℝ) ^ 2 * (poleLog σ + C₁ + (poleLog σ + C₂)) :=
    mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (by positivity)
  linarith

/-- **Ramakrishnan's Sparse-Set Strong Multiplicity One Theorem (Trace Form, $\overline{\delta}(T)
< 1 / (2 n^2)$)**: for rank $n \ge 2$, if $\pi_1, \pi_2 \in R$ belong to a tempered
Rankin–Selberg family and satisfy $a_{\pi_1}(v) = a_{\pi_2}(v)$ at all unramified places outside a
set $T$ of upper Dirichlet density strictly less than $1 / (2 n^2)$, then:
1. $\pi_1 = \pi_2$ globally
2. $\pi_{1, w} = \pi_{2, w}$ at *every* place $w \in P$ (including $T$ and ramified/archimedean
   places)
3. their Satake tuples are Weyl-equivalent at every unramified place $v \in V$
4. their local Euler factors $L_v(s, \pi_1) = L_v(s, \pi_2)$ coincide on $\mathrm{Re}(s) > 0$. -/
theorem global_equiv_of_trace_eq_outside_sparse {R P V L : Type*} {n : ℕ} (hn : 2 ≤ n)
    {F : SatakeGlobalFamily R P V L n}
    (hTemp : IsTemperedFamily F) (hRS : IsRankinSelbergDichotomy F)
    {π₁ π₂ : R} {T : Set V}
    (hT : upperDirichletDensity F.placeNorm T < ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal))
    (hagree : ∀ v : V, v ∉ T → familyTrace F π₁ v = familyTrace F π₂ v) :
    π₁ = π₂ ∧
      (∀ w : P, F.localClass π₁ w = F.localClass π₂ w) ∧
      (∀ v : V, IsWeylEquivalent (F.satakeAt π₁ v) (F.satakeAt π₂ v)) ∧
      ∀ (v : V) {s : ℂ}, 0 < s.re →
        localEulerFactor (F.placeNorm v) (F.satakeAt π₁ v) s =
          localEulerFactor (F.placeNorm v) (F.satakeAt π₂ v) s := by
  have heq : π₁ = π₂ := by
    by_contra hne
    exact not_forall_eq_outside_of_density_lt (P := ⟨n, familyTrace F π₁, familyTrace F π₂⟩)
      hTemp.1 hn (hTemp.isUnitarilyBoundedTrace π₁) (hTemp.isUnitarilyBoundedTrace π₂)
      (hRS.1 π₁) (hRS.1 π₂) (hRS.2 π₁ π₂ hne) hT hagree
  subst heq
  exact ⟨rfl, fun _ ↦ rfl, fun v ↦ IsWeylEquivalent.refl (F.satakeAt π₁ v), fun _ _ _ ↦ rfl⟩

/-- **Ramakrishnan's Sparse-Set Strong Multiplicity One Theorem (Local Isomorphism Form)**: if
$\pi_{1, v} \simeq \pi_{2, v}$ at every unramified place $v \notin T$ where
$\overline{\delta}(T) < 1 / (2 n^2)$ in a Satake-compatible tempered Rankin–Selberg family, then
$\pi_1 = \pi_2$ globally and $\pi_{1, w} = \pi_{2, w}$ at every place $w \in P$. -/
theorem global_equiv_of_localClass_eq_outside_sparse {R P V L : Type*} {n : ℕ} (hn : 2 ≤ n)
    {F : SatakeGlobalFamily R P V L n}
    (hTemp : IsTemperedFamily F) (hCompat : IsSatakeCompatible F)
    (hRS : IsRankinSelbergDichotomy F) {π₁ π₂ : R} {T : Set V}
    (hT : upperDirichletDensity F.placeNorm T < ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal))
    (hloc : ∀ v : V, v ∉ T →
      F.localClass π₁ (F.embedPlace v) = F.localClass π₂ (F.embedPlace v)) :
    π₁ = π₂ ∧ ∀ w : P, F.localClass π₁ w = F.localClass π₂ w := by
  have hagree : ∀ v : V, v ∉ T → familyTrace F π₁ v = familyTrace F π₂ v := fun v hv ↦
    ((hCompat.2 π₁ π₂ v).mp (hloc v hv)).satakeTrace_eq
  have hmain := global_equiv_of_trace_eq_outside_sparse hn hTemp hRS hT hagree
  exact ⟨hmain.1, hmain.2.1⟩

/-- **Fourth-Moment Cauchy–Schwarz Strong Multiplicity One ($\overline{\delta}(T) < 1 / (2 n^2)$,
Without Temperedness)**: if `F` satisfies `IsConvergentPlaceNorm`, `IsRankinSelbergDichotomy`, and
`HasFourthMomentFamilyBound` (pole constant $8 n^2$, so $4 / (8 n^2) = 1 / (2 n^2)$), then
trace agreement outside $T$ with $\overline{\delta}(T) < 1 / (2 n^2)$ forces $\pi_1 = \pi_2$ and
local equivalence at all places $w \in P$. -/
theorem global_equiv_of_fourthMoment_and_density_lt {R P V L : Type*} {n : ℕ} (hn : 2 ≤ n)
    {F : SatakeGlobalFamily R P V L n}
    (hconv : IsConvergentPlaceNorm F.placeNorm)
    (hRS : IsRankinSelbergDichotomy F) (hmom : HasFourthMomentFamilyBound F)
    {π₁ π₂ : R} {T : Set V}
    (hT : upperDirichletDensity F.placeNorm T < ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal))
    (hagree : ∀ v : V, v ∉ T → familyTrace F π₁ v = familyTrace F π₂ v) :
    π₁ = π₂ ∧ ∀ w : P, F.localClass π₁ w = F.localClass π₂ w := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hB₄_pos : 0 < 8 * (n : ℝ) ^ 2 := by nlinarith
  have hratio : (4 : ℝ) / (8 * (n : ℝ) ^ 2) = 1 / (2 * (n : ℝ) ^ 2) := by
    have hne : (n : ℝ) ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]
    ring
  have heq : π₁ = π₂ := by
    by_contra hne
    have hT' : upperDirichletDensity F.placeNorm T <
        ((4 / (8 * (n : ℝ) ^ 2) : ℝ) : EReal) := by
      rwa [hratio]
    have hinf := infinite_discrepancy_of_fourthMoment_lt
      hconv hB₄_pos (hRS.1 π₁) (hRS.1 π₂) (hRS.2 π₁ π₂ hne) (hmom π₁ π₂ hne) hT'
    rcases hinf.nonempty with ⟨v, hv⟩
    exact hv.1 (hagree v hv.2)
  subst heq
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- **Density-One Strong Multiplicity One Corollary ($\overline{\delta}(T) = 0$)**: agreement on a
set of Dirichlet density $1$ (complement of upper Dirichlet density $0$) implies global
equivalence $\pi_1 = \pi_2$ and local equivalence at every place $w \in P$. -/
theorem global_equiv_of_density_zero_exceptional {R P V L : Type*} {n : ℕ} (hn : 2 ≤ n)
    {F : SatakeGlobalFamily R P V L n}
    (hTemp : IsTemperedFamily F) (hRS : IsRankinSelbergDichotomy F)
    {π₁ π₂ : R} {T : Set V} (hT0 : upperDirichletDensity F.placeNorm T = 0)
    (hagree : ∀ v : V, v ∉ T → familyTrace F π₁ v = familyTrace F π₂ v) :
    π₁ = π₂ ∧ ∀ w : P, F.localClass π₁ w = F.localClass π₂ w := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpos : 0 < 1 / (2 * (n : ℝ) ^ 2) := one_div_pos.mpr (by nlinarith)
  have hT_lt : upperDirichletDensity F.placeNorm T < ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal) := by
    rw [hT0]
    exact EReal.coe_pos.mpr hpos
  have hmain := global_equiv_of_trace_eq_outside_sparse hn hTemp hRS hT_lt hagree
  exact ⟨hmain.1, hmain.2.1⟩

/-- **Jacquet–Shalika Classical Strong Multiplicity One (Finite Exceptional Set, LRS Bounds)**:
under ONLY `IsLrsBoundedFamily F` and `IsRankinSelbergDichotomy F` (requiring neither Ramanujan nor
fourth-moment bounds), trace agreement outside ANY finite set $T$ of unramified places forces
$\pi_1 = \pi_2$ globally and $\pi_{1, w} = \pi_{2, w}$ at every place $w \in P$. -/
theorem global_equiv_of_finite_exceptional_lrs {R P V L : Type*} {n : ℕ}
    {F : SatakeGlobalFamily R P V L n}
    (hLrs : IsLrsBoundedFamily F) (hRS : IsRankinSelbergDichotomy F)
    {π₁ π₂ : R} {T : Set V} (hT : T.Finite)
    (hagree : ∀ v : V, v ∉ T → familyTrace F π₁ v = familyTrace F π₂ v) :
    π₁ = π₂ ∧ ∀ w : P, F.localClass π₁ w = F.localClass π₂ w := by
  have heq : π₁ = π₂ := by
    by_contra hne
    have hinf := infinite_discrepancy_outside_finite_of_lrs hLrs.1.1
      (hLrs.2 π₁) (hLrs.2 π₂) (hRS.1 π₁) (hRS.1 π₂) (hRS.2 π₁ π₂ hne) hT
    rcases hinf.nonempty with ⟨v, hv⟩
    exact hv.1 (hagree v hv.2)
  subst heq
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- **Quantitative Separation-Density Lower Bound for Inequivalent Representations**: whenever
$\pi_1 \ne \pi_2$ in a rank-$n$ ($n \ge 2$) tempered Rankin–Selberg family, both the trace
discrepancy set $\{v : a_{\pi_1}(v) \ne a_{\pi_2}(v)\}$ and the Satake non-equivalence set
$\{v : \alpha_{\pi_1}(v) \not\sim_{S_n} \alpha_{\pi_2}(v)\}$ have upper Dirichlet density at least
$1 / (2 n^2)$ (and are infinite). -/
theorem separation_density_ge_inv_two_sq_of_ne {R P V L : Type*} {n : ℕ} (hn : 2 ≤ n)
    {F : SatakeGlobalFamily R P V L n}
    (hTemp : IsTemperedFamily F) (hRS : IsRankinSelbergDichotomy F)
    {π₁ π₂ : R} (hne : π₁ ≠ π₂) :
    ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal) ≤
        upperDirichletDensity F.placeNorm (discrepancySet (familyTrace F π₁) (familyTrace F π₂)) ∧
      ((1 / (2 * (n : ℝ) ^ 2) : ℝ) : EReal) ≤
        upperDirichletDensity F.placeNorm
          {v : V | ¬ IsWeylEquivalent (F.satakeAt π₁ v) (F.satakeAt π₂ v)} ∧
      (discrepancySet (familyTrace F π₁) (familyTrace F π₂)).Infinite := by
  have hempty_le : upperDirichletDensity F.placeNorm (∅ : Set V) ≤ ((0 : ℝ) : EReal) := by
    simp
  have hraw := upperDirichletDensity_discrepancy_diff_ge hTemp.1 hn
    (hTemp.isUnitarilyBoundedTrace π₁) (hTemp.isUnitarilyBoundedTrace π₂)
    (hRS.1 π₁) (hRS.1 π₂) (hRS.2 π₁ π₂ hne) hempty_le
  simp only [Set.sdiff_empty, mul_zero, sub_zero] at hraw
  have hsub : discrepancySet (familyTrace F π₁) (familyTrace F π₂) ⊆
      {v : V | ¬ IsWeylEquivalent (F.satakeAt π₁ v) (F.satakeAt π₂ v)} :=
    fun v hv hweyl ↦ hv hweyl.satakeTrace_eq
  have hweyl_ge := le_trans hraw (upperDirichletDensity_mono hTemp.1 hsub)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpos : (0 : EReal) <
      upperDirichletDensity F.placeNorm (discrepancySet (familyTrace F π₁) (familyTrace F π₂)) :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (one_div_pos.mpr (by nlinarith))) hraw
  exact ⟨hraw, hweyl_ge, infinite_of_upperDirichletDensity_pos hTemp.1.1 hpos⟩

/-- Rank-$2$ specialization of quantitative trace separation: for distinct $\pi_1 \ne \pi_2$ on
$\mathrm{GL}_2$, $\overline{\delta}(\{v : a_{\pi_1}(v) \ne a_{\pi_2}(v)\}) \ge 1 / 8$. -/
theorem separation_density_ge_one_eighth_rank_two {R P V L : Type*}
    {F : SatakeGlobalFamily R P V L 2}
    (hTemp : IsTemperedFamily F) (hRS : IsRankinSelbergDichotomy F)
    {π₁ π₂ : R} (hne : π₁ ≠ π₂) :
    ((1 / 8 : ℝ) : EReal) ≤
      upperDirichletDensity F.placeNorm (discrepancySet (familyTrace F π₁) (familyTrace F π₂)) := by
  have h := (separation_density_ge_inv_two_sq_of_ne (by norm_num : 2 ≤ 2) hTemp hRS hne).1
  norm_num at h
  exact h

/-- Rank-$3$ specialization of quantitative trace separation: for distinct $\pi_1 \ne \pi_2$ on
$\mathrm{GL}_3$, $\overline{\delta}(\{v : a_{\pi_1}(v) \ne a_{\pi_2}(v)\}) \ge 1 / 18$. -/
theorem separation_density_ge_inv_eighteen_rank3 {R P V L : Type*}
    {F : SatakeGlobalFamily R P V L 3}
    (hTemp : IsTemperedFamily F) (hRS : IsRankinSelbergDichotomy F)
    {π₁ π₂ : R} (hne : π₁ ≠ π₂) :
    ((1 / 18 : ℝ) : EReal) ≤
      upperDirichletDensity F.placeNorm (discrepancySet (familyTrace F π₁) (familyTrace F π₂)) := by
  have h := (separation_density_ge_inv_two_sq_of_ne (by norm_num : 2 ≤ 3) hTemp hRS hne).1
  norm_num at h
  exact h

end RamakrishnanStrongMultiplicityOne

/-! ### 3. All-Rank Satake Ground Realizations and Quadratic-Twist Sharpness -/

section GroundSatakeRealizationsAndTwistSharpness

/-- Product identity $\frac{1 + i\sqrt{3}}{2} \cdot \frac{1 - i\sqrt{3}}{2} = 1$ in $\mathbb{C}$. -/
theorem sixth_root_mul_conj :
    ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
      ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  calc
    ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      (1 / 4 : ℂ) - (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * (Complex.I ^ 2) := by
        push_cast
        ring
    _ = 1 := by
      rw [hsq3, Complex.I_sq]
      ring

/-- Primitive sixth root of unity $\omega_+ = \frac{1 + i\sqrt{3}}{2} \in \mathbb{C}^\times$. -/
noncomputable def sixthRootPos : ℂˣ where
  val := (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  inv := (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  val_inv := sixth_root_mul_conj
  inv_val := by
    rw [mul_comm]
    exact sixth_root_mul_conj

/-- Conjugate sixth root of unity $\omega_- = \frac{1 - i\sqrt{3}}{2} \in \mathbb{C}^\times$. -/
noncomputable def sixthRootNeg : ℂˣ where
  val := (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  inv := (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  val_inv := by
    rw [mul_comm]
    exact sixth_root_mul_conj
  inv_val := sixth_root_mul_conj

/-- Both `sixthRootPos` and `sixthRootNeg` have unit modulus $1$, and their sum equals $1$. -/
theorem norm_and_sum_sixthRoots :
    ‖(sixthRootPos : ℂ)‖ = 1 ∧ ‖(sixthRootNeg : ℂ)‖ = 1 ∧
      (sixthRootPos : ℂ) + (sixthRootNeg : ℂ) = 1 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hnsq_pos : Complex.normSq (sixthRootPos : ℂ) = 1 := by
    have hre : (sixthRootPos : ℂ).re = 1 / 2 := by simp [sixthRootPos]
    have him : (sixthRootPos : ℂ).im = Real.sqrt 3 / 2 := by simp [sixthRootPos]
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  have hnsq_neg : Complex.normSq (sixthRootNeg : ℂ) = 1 := by
    have hre : (sixthRootNeg : ℂ).re = 1 / 2 := by simp [sixthRootNeg]
    have him : (sixthRootNeg : ℂ).im = -(Real.sqrt 3 / 2) := by simp [sixthRootNeg]
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  have hn₁ : ‖(sixthRootPos : ℂ)‖ = 1 := by
    rw [Complex.norm_def, hnsq_pos, Real.sqrt_one]
  have hn₂ : ‖(sixthRootNeg : ℂ)‖ = 1 := by
    rw [Complex.norm_def, hnsq_neg, Real.sqrt_one]
  refine ⟨hn₁, hn₂, ?_⟩
  dsimp [sixthRootPos, sixthRootNeg]
  ring

/-- Canonical tempered rank-$n$ Satake tuple $(\zeta_1, \dots, \zeta_n) \in (\mathbb{C}^\times)^n$
whose trace equals $1$ for every $n \ge 1$ (constructed from $(\omega_+, \omega_-)$ at $n = 2$ and
appending cancelling $(1, -1)$ pairs for $n \ge 3$). -/
noncomputable def unitTraceSatakeTuple : (n : ℕ) → Fin n → ℂˣ
  | 0 => Fin.elim0
  | 1 => fun _ ↦ 1
  | 2 => Fin.cons sixthRootPos (Fin.cons sixthRootNeg Fin.elim0)
  | m + 3 => Fin.cons 1 (Fin.cons (-1) (unitTraceSatakeTuple (m + 1)))

/-- `unitTraceSatakeTuple n` is tempered ($\|\zeta_j\| = 1$) for every $n \in \mathbb{N}$. -/
theorem isTemperedSatake_unitTraceSatakeTuple :
    ∀ n : ℕ, IsTemperedSatake (unitTraceSatakeTuple n)
  | 0 => fun j ↦ Fin.elim0 j
  | 1 => fun _ ↦ by simp [unitTraceSatakeTuple]
  | 2 => fun j ↦ by
    refine Fin.cases ?_ (fun j₁ ↦ Fin.cases ?_ (fun j₂ ↦ Fin.elim0 j₂) j₁) j
    · exact norm_and_sum_sixthRoots.1
    · exact norm_and_sum_sixthRoots.2.1
  | m + 3 => fun j ↦ by
    refine Fin.cases ?_ (fun j₁ ↦ Fin.cases ?_ (fun j₂ ↦ ?_) j₁) j
    · simp [unitTraceSatakeTuple]
    · simp [unitTraceSatakeTuple]
    · simpa [unitTraceSatakeTuple] using isTemperedSatake_unitTraceSatakeTuple (m + 1) j₂

/-- For every $n \ge 1$ (and hence every rank $n \ge 2$), `satakeTrace (unitTraceSatakeTuple n) =
1`. -/
theorem satakeTrace_unitTraceSatakeTuple :
    ∀ {n : ℕ}, 1 ≤ n → satakeTrace (unitTraceSatakeTuple n) = 1
  | 0, hn => False.elim (Nat.not_succ_le_zero 0 hn)
  | 1, _ => by simp [satakeTrace, unitTraceSatakeTuple]
  | 2, _ => by
    simp only [satakeTrace, unitTraceSatakeTuple, Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one]
    exact norm_and_sum_sixthRoots.2.2
  | m + 3, _ => by
    have ih : satakeTrace (unitTraceSatakeTuple (m + 1)) = 1 :=
      satakeTrace_unitTraceSatakeTuple (Nat.le_add_left 1 m)
    unfold satakeTrace unitTraceSatakeTuple
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Units.val_one, Units.val_neg]
    calc
      (1 : ℂ) + (-1 + ∑ x : Fin (m + 1), (unitTraceSatakeTuple (m + 1) x : ℂ)) =
          satakeTrace (unitTraceSatakeTuple (m + 1)) := by
        unfold satakeTrace
        ring
      _ = 1 := ih

/-- Quadratic unit-character $\chi_{\mathrm{half}} : \mathrm{ShellPlace}(2) \to \mathbb{C}^\times$
taking value $-1$ on `halfShellSet` and $+1$ on its complement. -/
def halfShellUnitChar (v : ShellPlace 2) : ℂˣ :=
  if v.2.1 < shellBlockQuota 2 v.1 then -1 else 1

/-- Coercion of `halfShellUnitChar` to $\mathbb{C}$ matches `halfShellSign`, and its norm is $1$. -/
theorem coe_and_norm_halfShellUnitChar (v : ShellPlace 2) :
    ((halfShellUnitChar v : ℂˣ) : ℂ) = halfShellSign v ∧ ‖(halfShellUnitChar v : ℂ)‖ = 1 := by
  rw [halfShellSign_apply]
  dsimp [halfShellUnitChar]
  by_cases hv : v.2.1 < shellBlockQuota 2 v.1
  · simp [hv]
  · simp [hv]

/-- All-rank ($n \in \mathbb{N}$) global automorphic Satake family on $R = \mathrm{Bool}$ (`false` =
base representation $\pi_1$, `true` = quadratic twist $\pi_2 = \pi_1 \otimes \chi_{\mathrm{half}}$),
with full place set $P = \mathrm{Option}(\mathrm{ShellPlace}(2))$ (`none` representing the
archimedean/ramified place and `some v` the unramified finite places). -/
noncomputable def quadraticTwistFamily (n : ℕ) :
    SatakeGlobalFamily Bool (Option (ShellPlace 2)) (ShellPlace 2) (Multiset ℂ) n where
  embedPlace := some
  placeNorm := shellNorm 2
  localClass := fun b w ↦
    match w with
    | some v =>
      satakeMultiset
        (if b then twistSatake (halfShellUnitChar v) (unitTraceSatakeTuple n)
         else unitTraceSatakeTuple n)
    | none => if b then {(-1 : ℂ)} else {(1 : ℂ)}
  satakeAt := fun b v ↦
    if b then twistSatake (halfShellUnitChar v) (unitTraceSatakeTuple n)
    else unitTraceSatakeTuple n

/-- Closed ground producer #1 for `SatakeGlobalFamily`: rank-$2$ ($\mathrm{GL}_2$) Satake family. -/
noncomputable def rankTwoSatakeFamily :
    SatakeGlobalFamily Bool (Option (ShellPlace 2)) (ShellPlace 2) (Multiset ℂ) 2 :=
  quadraticTwistFamily 2

private theorem two_mul_quota_bounds :
    0 < 2 * shellBlockQuota 2 0 ∧ 1 < 2 * shellBlockQuota 2 0 := by
  have h := one_le_shellBlockQuota 2 0
  omega

/-- Closed ground producer #2 for `SatakeGlobalFamily`: rank-$3$ ($\mathrm{GL}_3$) Satake family
with shifted norm $2 N_2(v) \ge 4$, permuted place embedding, conjugate-ordered Satake tuples,
and distinct archimedean classes, varying every field relative to `rankTwoSatakeFamily`. -/
noncomputable def rankThreeSatakeFamily :
    SatakeGlobalFamily Bool (Option (ShellPlace 2)) (ShellPlace 2) (Multiset ℂ) 3 where
  embedPlace := fun v ↦ some ⟨v.1, Fin.rev v.2⟩
  placeNorm := fun v ↦ 2 * shellNorm 2 v
  localClass := fun b w ↦
    match w with
    | some u =>
      satakeMultiset
        (if b then
          twistSatake (halfShellUnitChar ⟨u.1, Fin.rev u.2⟩)
            (Fin.cons (-1) (Fin.cons 1 (unitTraceSatakeTuple 1)))
        else Fin.cons (-1) (Fin.cons 1 (unitTraceSatakeTuple 1)))
    | none => if b then {(-2 : ℂ)} else {(2 : ℂ)}
  satakeAt := fun b v ↦
    if b then
      twistSatake (halfShellUnitChar v) (Fin.cons (-1) (Fin.cons 1 (unitTraceSatakeTuple 1)))
    else Fin.cons (-1) (Fin.cons 1 (unitTraceSatakeTuple 1))

/-- Closed ground producer #3 for `SatakeGlobalFamily` at rank $2$, varying all four structure
fields (`embedPlace`, `placeNorm`, `localClass`, `satakeAt`) relative to `rankTwoSatakeFamily` on
the identical carrier type. -/
noncomputable def rankTwoShiftedSatakeFamily :
    SatakeGlobalFamily Bool (Option (ShellPlace 2)) (ShellPlace 2) (Multiset ℂ) 2 where
  embedPlace := fun v ↦ some ⟨v.1, Fin.rev v.2⟩
  placeNorm := fun v ↦ 2 * shellNorm 2 v
  localClass := fun b w ↦
    match w with
    | some u =>
      satakeMultiset
        (if b then
          twistSatake (halfShellUnitChar ⟨u.1, Fin.rev u.2⟩)
            (Fin.cons sixthRootNeg (Fin.cons sixthRootPos Fin.elim0))
        else Fin.cons sixthRootNeg (Fin.cons sixthRootPos Fin.elim0))
    | none => if b then {(-2 : ℂ)} else {(2 : ℂ)}
  satakeAt := fun b v ↦
    if b then
      twistSatake (halfShellUnitChar v)
        (Fin.cons sixthRootNeg (Fin.cons sixthRootPos Fin.elim0))
    else Fin.cons sixthRootNeg (Fin.cons sixthRootPos Fin.elim0)

/-- Trace identification: `familyTrace (quadraticTwistFamily n)` coincides with
`(generalRankTwistPair n).firstTrace` at `false` and `(generalRankTwistPair n).secondTrace` at
`true` for all $n \ge 1$. -/
theorem familyTrace_quadraticTwistFamily_eq {n : ℕ} (hn : 1 ≤ n) :
    familyTrace (quadraticTwistFamily n) false = (generalRankTwistPair n).firstTrace ∧
      familyTrace (quadraticTwistFamily n) true = (generalRankTwistPair n).secondTrace := by
  have htr := satakeTrace_unitTraceSatakeTuple hn
  constructor
  · funext v
    rw [familyTrace_apply]
    change satakeTrace (unitTraceSatakeTuple n) = 1
    exact htr
  · funext v
    rw [familyTrace_apply]
    change satakeTrace (twistSatake (halfShellUnitChar v) (unitTraceSatakeTuple n)) =
      (halfShellSign v : ℂ)
    rw [satakeTrace_twistSatake, htr, mul_one, (coe_and_norm_halfShellUnitChar v).1]

/-- Ground instantiation of all family predicates (`IsTemperedFamily`, `IsLrsBoundedFamily`,
`IsSatakeCompatible`, `IsRankinSelbergDichotomy`, `HasFourthMomentFamilyBound`) on
`quadraticTwistFamily n` for every rank $n \ge 2$. -/
theorem quadraticTwistFamily_satisfies_all_predicates {n : ℕ} (hn : 2 ≤ n) :
    IsTemperedFamily (quadraticTwistFamily n) ∧
      IsLrsBoundedFamily (quadraticTwistFamily n) ∧
      IsSatakeCompatible (quadraticTwistFamily n) ∧
      IsRankinSelbergDichotomy (quadraticTwistFamily n) ∧
      HasFourthMomentFamilyBound (quadraticTwistFamily n) := by
  have hn1 : 1 ≤ n := by omega
  rcases isConvergentPlaceNorm_and_pole_shellNorm (d := 2) (by norm_num) with ⟨hconv, C₀, hC₀⟩
  rcases familyTrace_quadraticTwistFamily_eq hn1 with ⟨htr_f, htr_t⟩
  rcases generalRankTwistPair_satisfies_all_predicates hn with
    ⟨_, _, _, hpole₁, hpole₂, hcross_ft⟩
  have hTemp : IsTemperedFamily (quadraticTwistFamily n) := by
    refine ⟨hconv, fun b v ↦ ?_⟩
    cases b
    · simpa [quadraticTwistFamily] using isTemperedSatake_unitTraceSatakeTuple n
    · simpa [quadraticTwistFamily] using
        (isTemperedSatake_unitTraceSatakeTuple n).twist (coe_and_norm_halfShellUnitChar v).2
  have hLrs : IsLrsBoundedFamily (quadraticTwistFamily n) := hTemp.to_isLrsBoundedFamily hn
  have hCompat : IsSatakeCompatible (quadraticTwistFamily n) := by
    refine ⟨Option.some_injective _, fun b₁ b₂ v ↦ ?_⟩
    dsimp [quadraticTwistFamily]
    exact (isWeylEquivalent_iff_satakeMultiset_eq _ _).symm
  have hRS : IsRankinSelbergDichotomy (quadraticTwistFamily n) := by
    refine ⟨fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_⟩
    · change HasSimpleSelfPole (shellNorm 2) (familyTrace (quadraticTwistFamily n) b)
      cases b
      · rwa [htr_f]
      · rwa [htr_t]
    · change HasBoundedCrossSum (shellNorm 2)
        (familyTrace (quadraticTwistFamily n) b₁) (familyTrace (quadraticTwistFamily n) b₂)
      cases b₁
      · cases b₂
        · exact False.elim (hne rfl)
        · rwa [htr_f, htr_t]
      · cases b₂
        · rw [htr_t, htr_f]
          rcases hcross_ft with ⟨hcr_sum, C_cr, hC_cr⟩
          refine ⟨fun σ hσ ↦ (hcr_sum σ hσ).congr (fun v ↦ ?_),
            C_cr, fun σ hσ₁ hσ₂ ↦ ?_⟩
          · rw [crossTraceRe_comm]
          · have heq : weightedPlaceSum (shellNorm 2)
                (crossTraceRe (generalRankTwistPair n).secondTrace
                  (generalRankTwistPair n).firstTrace) Set.univ σ =
                weightedPlaceSum (shellNorm 2)
                  (crossTraceRe (generalRankTwistPair n).firstTrace
                    (generalRankTwistPair n).secondTrace) Set.univ σ := by
              rw [weightedPlaceSum_apply, weightedPlaceSum_apply]
              refine tsum_congr fun v ↦ ?_
              simp only [Set.indicator_univ, crossTraceRe_comm]
            rw [heq]
            exact hC_cr σ hσ₁ hσ₂
        · exact False.elim (hne rfl)
  have hbd16 : ∀ (b₁ b₂ : Bool), b₁ ≠ b₂ → ∀ v : ShellPlace 2,
      (traceDiffSq (familyTrace (quadraticTwistFamily n) b₁)
        (familyTrace (quadraticTwistFamily n) b₂) v) ^ 2 ≤ 16 := by
    intro b₁ b₂ hne v
    have hpt : traceDiffSq (generalRankTwistPair n).firstTrace
        (generalRankTwistPair n).secondTrace v ≤ 4 := by
      rw [traceDiffSq_apply, generalRankTwistPair_def]
      dsimp only
      rw [halfShellSign_apply]
      by_cases hv : v.2.1 < shellBlockQuota 2 v.1
      · simp only [hv, ↓reduceIte]
        norm_num
      · simp only [hv, ↓reduceIte]
        norm_num
    have hsymm : traceDiffSq (familyTrace (quadraticTwistFamily n) b₁)
        (familyTrace (quadraticTwistFamily n) b₂) v =
        traceDiffSq (generalRankTwistPair n).firstTrace
          (generalRankTwistPair n).secondTrace v := by
      cases b₁
      · cases b₂
        · exact False.elim (hne rfl)
        · rw [htr_f, htr_t]
      · cases b₂
        · rw [htr_t, htr_f, traceDiffSq_comm]
        · exact False.elim (hne rfl)
    rw [hsymm]
    nlinarith [traceDiffSq_nonneg (generalRankTwistPair n).firstTrace
      (generalRankTwistPair n).secondTrace v]
  have hMom : HasFourthMomentFamilyBound (quadraticTwistFamily n) := by
    intro b₁ b₂ hne
    change HasFourthMomentLogBound (shellNorm 2) (8 * (n : ℝ) ^ 2)
      (familyTrace (quadraticTwistFamily n) b₁) (familyTrace (quadraticTwistFamily n) b₂)
    have hge : (16 : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by
      have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      nlinarith
    have hsum₄ : ∀ σ : ℝ, 1 < σ →
        Summable (fun v : ShellPlace 2 ↦
          (traceDiffSq (familyTrace (quadraticTwistFamily n) b₁)
            (familyTrace (quadraticTwistFamily n) b₂) v) ^ 2 *
            dirichletWeight (shellNorm 2) σ v) := fun σ hσ ↦
      Summable.of_nonneg_of_le
        (fun v ↦ mul_nonneg (sq_nonneg _) (dirichletWeight_nonneg hconv.1 σ v))
        (fun v ↦ mul_le_mul_of_nonneg_right (hbd16 b₁ b₂ hne v)
          (dirichletWeight_nonneg hconv.1 σ v))
        ((hconv.2 σ hσ).mul_left 16)
    refine ⟨by positivity, hsum₄, 16 * C₀, fun σ hσ₁ hσ₂ ↦ ?_⟩
    have hle16 : weightedPlaceSum (shellNorm 2)
        (fun v ↦ (traceDiffSq (familyTrace (quadraticTwistFamily n) b₁)
          (familyTrace (quadraticTwistFamily n) b₂) v) ^ 2) Set.univ σ ≤
        16 * partialDirichletSum (shellNorm 2) Set.univ σ := by
      rw [weightedPlaceSum_apply, partialDirichletSum_eq_tsum, ← tsum_mul_left]
      simp only [Set.indicator_univ]
      exact (hsum₄ σ hσ₁).tsum_le_tsum
        (fun v ↦ mul_le_mul_of_nonneg_right (hbd16 b₁ b₂ hne v)
          (dirichletWeight_nonneg hconv.1 σ v))
        ((hconv.2 σ hσ₁).mul_left 16)
    have h16_univ : 16 * partialDirichletSum (shellNorm 2) Set.univ σ ≤
        16 * poleLog σ + 16 * C₀ := by
      linarith [(abs_le.mp (hC₀ σ hσ₁ hσ₂)).2]
    have h16_le := mul_le_mul_of_nonneg_right hge (le_of_lt (poleLog_pos hσ₁ hσ₂))
    linarith
  exact ⟨hTemp, hLrs, hCompat, hRS, hMom⟩

/-- Parameter-free closed ground realization instantiating predicates on `unitTraceSatakeTuple 2`,
`rankTwoSatakeFamily`, `rankThreeSatakeFamily`, and `rankTwoShiftedSatakeFamily`. -/
theorem rankTwoSatakeFamily_satisfies_all_predicates :
    IsTemperedSatake (unitTraceSatakeTuple 2) ∧
      IsWeylEquivalent (unitTraceSatakeTuple 2)
        (Fin.cons sixthRootNeg (Fin.cons sixthRootPos Fin.elim0)) ∧
      IsTemperedFamily rankTwoSatakeFamily ∧
      IsLrsBoundedFamily rankTwoSatakeFamily ∧
      IsSatakeCompatible rankTwoShiftedSatakeFamily ∧
      IsSatakeCompatible rankThreeSatakeFamily ∧
      IsRankinSelbergDichotomy rankTwoSatakeFamily := by
  rcases quadraticTwistFamily_satisfies_all_predicates (by norm_num : 2 ≤ 2) with
    ⟨h₁, h₂, _, h₄, _⟩
  have hweyl : IsWeylEquivalent (unitTraceSatakeTuple 2)
      (Fin.cons sixthRootNeg (Fin.cons sixthRootPos Fin.elim0)) := by
    refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j₁ ↦ Fin.cases ?_ (fun j₂ ↦ Fin.elim0 j₂) j₁) j
    · rfl
    · rfl
  have hrev : ∀ u : ShellPlace 2, (⟨u.1, Fin.rev (Fin.rev u.2)⟩ : ShellPlace 2) = u := by
    rintro ⟨m, j⟩
    simp [Fin.rev_rev]
  have hinj : Function.Injective rankTwoShiftedSatakeFamily.embedPlace := fun v₁ v₂ h ↦ by
    have hs : (⟨v₁.1, Fin.rev v₁.2⟩ : ShellPlace 2) = ⟨v₂.1, Fin.rev v₂.2⟩ :=
      Option.some.inj h
    have hinv := congrArg (fun u : ShellPlace 2 ↦ (⟨u.1, Fin.rev u.2⟩ : ShellPlace 2)) hs
    dsimp at hinv
    rwa [hrev v₁, hrev v₂] at hinv
  have hcomp_sh : IsSatakeCompatible rankTwoShiftedSatakeFamily := by
    refine ⟨hinj, fun b₁ b₂ v ↦ ?_⟩
    dsimp [rankTwoShiftedSatakeFamily]
    rw [hrev v]
    exact (isWeylEquivalent_iff_satakeMultiset_eq _ _).symm
  have hcomp_three : IsSatakeCompatible rankThreeSatakeFamily := by
    refine ⟨hinj, fun b₁ b₂ v ↦ ?_⟩
    dsimp [rankThreeSatakeFamily]
    rw [hrev v]
    exact (isWeylEquivalent_iff_satakeMultiset_eq _ _).symm
  exact ⟨isTemperedSatake_unitTraceSatakeTuple 2, hweyl, h₁, h₂, hcomp_sh, hcomp_three, h₄⟩

/-- Parameter-free closed ground realization for `HasFourthMomentFamilyBound`,
`HasFourthMomentLogBound`, and pairwise separation across all four structure fields between
`rankTwoSatakeFamily` and `rankTwoShiftedSatakeFamily`. -/
theorem hasFourthMoment_rankTwoSatakeFamily :
    HasFourthMomentFamilyBound rankTwoSatakeFamily ∧
      HasFourthMomentLogBound (shellNorm 2) (8 * (2 : ℝ) ^ 2)
        (familyTrace rankTwoSatakeFamily false) (familyTrace rankTwoSatakeFamily true) ∧
      rankTwoSatakeFamily.embedPlace ≠ rankTwoShiftedSatakeFamily.embedPlace ∧
      rankTwoSatakeFamily.placeNorm ≠ rankTwoShiftedSatakeFamily.placeNorm ∧
      rankTwoSatakeFamily.localClass ≠ rankTwoShiftedSatakeFamily.localClass ∧
      rankTwoSatakeFamily.satakeAt ≠ rankTwoShiftedSatakeFamily.satakeAt := by
  rcases quadraticTwistFamily_satisfies_all_predicates (by norm_num : 2 ≤ 2) with
    ⟨_, _, _, _, hm⟩
  let hv₀ : ShellPlace 2 := ⟨0, ⟨0, two_mul_quota_bounds.1⟩⟩
  have hne_emb : rankTwoSatakeFamily.embedPlace ≠ rankTwoShiftedSatakeFamily.embedPlace :=
    fun h ↦ by
      have h0 : hv₀ = ⟨hv₀.1, Fin.rev hv₀.2⟩ := Option.some.inj (congrFun h hv₀)
      have hval : hv₀.2.1 = (Fin.rev hv₀.2).1 :=
        congrArg (fun x : ShellPlace 2 ↦ x.2.1) h0
      dsimp [hv₀, Fin.rev] at hval
      have hq : 1 < 2 * shellBlockQuota 2 0 := two_mul_quota_bounds.2
      omega
  have hne_norm : rankTwoSatakeFamily.placeNorm ≠ rankTwoShiftedSatakeFamily.placeNorm :=
    fun h ↦ by
      have h0 := congrFun h hv₀
      dsimp [rankTwoSatakeFamily, quadraticTwistFamily, rankTwoShiftedSatakeFamily] at h0
      linarith [isAdmissiblePlaceNorm_shellNorm 2 hv₀]
  have hne_cls : rankTwoSatakeFamily.localClass ≠ rankTwoShiftedSatakeFamily.localClass :=
    fun h ↦ by
      have h0 := congrFun (congrFun h false) none
      dsimp [rankTwoSatakeFamily, quadraticTwistFamily, rankTwoShiftedSatakeFamily] at h0
      have hmem : (1 : ℂ) ∈ ({(2 : ℂ)} : Multiset ℂ) := by
        rw [← h0]
        simp
      simp at hmem
  have hne_sat : rankTwoSatakeFamily.satakeAt ≠ rankTwoShiftedSatakeFamily.satakeAt :=
    fun h ↦ by
      have h0 := congrFun (congrFun (congrFun h false) hv₀) 0
      dsimp [rankTwoSatakeFamily, quadraticTwistFamily, rankTwoShiftedSatakeFamily,
        unitTraceSatakeTuple] at h0
      rw [Fin.cons_zero, Fin.cons_zero] at h0
      have him : (sixthRootPos : ℂ).im = (sixthRootNeg : ℂ).im :=
        congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h0
      have him₁ : (sixthRootPos : ℂ).im = Real.sqrt 3 / 2 := by simp [sixthRootPos]
      have him₂ : (sixthRootNeg : ℂ).im = -(Real.sqrt 3 / 2) := by simp [sixthRootNeg]
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  exact ⟨hm, hm false true Bool.false_ne_true, hne_emb, hne_norm, hne_cls, hne_sat⟩

/-- **Quadratic Character Twist Sharpness for Unitary $\mathrm{GL}_n$ ($n \ge 2$)**: the base
representation `false` ($\pi_1$) and its quadratic twist `true` ($\pi_2 = \pi_1 \otimes
\chi_{\mathrm{half}}$) in `quadraticTwistFamily n` are globally and archimedeanly inequivalent, yet
locally Weyl-isomorphic at *every* unramified place outside `halfShellSet` of upper Dirichlet
density $1 / 2$, exhibiting $1 / (2 n^2) \le 1 / 8 < 1 / 2$. -/
theorem quadraticTwistFamily_half_density_sharpness {n : ℕ} (hn : 2 ≤ n) :
    upperDirichletDensity (quadraticTwistFamily n).placeNorm halfShellSet =
        ((1 / 2 : ℝ) : EReal) ∧
      (∀ v : ShellPlace 2, v ∉ halfShellSet →
        (quadraticTwistFamily n).localClass false ((quadraticTwistFamily n).embedPlace v) =
          (quadraticTwistFamily n).localClass true ((quadraticTwistFamily n).embedPlace v)) ∧
      (quadraticTwistFamily n).localClass false none ≠
        (quadraticTwistFamily n).localClass true none ∧
      1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 8 ∧
      (1 / 8 : ℝ) < 1 / 2 := by
  have htw := quadraticTwist_halfShell_sharpness hn
  have hloc : ∀ v : ShellPlace 2, v ∉ halfShellSet →
      (quadraticTwistFamily n).localClass false ((quadraticTwistFamily n).embedPlace v) =
        (quadraticTwistFamily n).localClass true ((quadraticTwistFamily n).embedPlace v) := by
    intro v hv
    have hv' : ¬ v.2.1 < shellBlockQuota 2 v.1 := hv
    have hchar : halfShellUnitChar v = 1 := by simp [halfShellUnitChar, hv']
    have htwist : twistSatake (1 : ℂˣ) (unitTraceSatakeTuple n) = unitTraceSatakeTuple n := by
      ext j
      simp [twistSatake]
    simp [quadraticTwistFamily, hchar, htwist]
  have harch_ne : (quadraticTwistFamily n).localClass false none ≠
      (quadraticTwistFamily n).localClass true none := by
    dsimp [quadraticTwistFamily]
    intro heq
    have hmem : (1 : ℂ) ∈ ({(-1 : ℂ)} : Multiset ℂ) := by
      rw [← heq]
      simp
    simp at hmem
    norm_num at hmem
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hle_eighth : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact ⟨htw.1, hloc, harch_ne, hle_eighth, by norm_num⟩

end GroundSatakeRealizationsAndTwistSharpness

end NumberTheory.Automorphic.DensityOneEquivalence
