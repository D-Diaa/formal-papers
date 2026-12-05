module

public import PaperLib.Geometry.Incidence.LaguerrePlane.DualPseudoOval

import Mathlib.Tactic.LinearCombination

/-!
# Classical Miquelian Parabolic Laguerre Planes and Dual Pseudo-Oval Realizations

This module constructs the classical Miquelian parabolic Laguerre plane
$\mathcal{L}_{\mathrm{M}}(F)$ over any field $F$, proves that it satisfies the Laguerre plane
axioms and is canonically isomorphic to the dual pseudo-oval Laguerre plane
$\mathcal{L}(\overline{\mathcal{O}}_{\mathrm{M}}(F))$ of its parabolic evaluation hyperplanes
(hence is an elation Laguerre plane over every field $F$), establishes its finite order $|F|$ and
`LaguerrePlane.IsDualPseudoOval` structure over any finite field $F$, and instantiates the
odd-characteristic model over $\mathbb{Z}/3\mathbb{Z}$.

## Main declarations

* `LaguerrePlane.miquelianEvalLinear`, `LaguerrePlane.miquelianEvalThree`,
  `LaguerrePlane.miquelianTangentBasis`, `LaguerrePlane.miquelianLaguerrePlane`,
  `LaguerrePlane.isLaguerrePlane_miquelianLaguerrePlane`: parabolic evaluation functionals,
  tangent-circle basis vectors, the classical Miquelian Laguerre plane
  $\mathcal{L}_{\mathrm{M}}(F)$, and verification of `LaguerrePlane.IsLaguerrePlane`.
* `LaguerrePlane.miquelianLineSubspace`, `LaguerrePlane.miquelianLineSubspace_injective`,
  `LaguerrePlane.miquelianQuotEquiv`, `LaguerrePlane.miquelianLineSetEquiv`,
  `LaguerrePlane.miquelianDualPseudoOval`, `LaguerrePlane.miquelianDualPseudoOvalIso`,
  `LaguerrePlane.isIso_miquelianDualPseudoOvalIso`,
  `LaguerrePlane.isElationLaguerrePlane_miquelianLaguerrePlane`,
  `LaguerrePlane.miquelianLineSubspace_sup_eq_top`,
  `LaguerrePlane.miquelianLineSubspace_inf_inf_eq_bot`: parabolic hyperplane family
  $\overline{\mathcal{O}}_{\mathrm{M}}(F)$, canonical isomorphism
  $\mathcal{L}_{\mathrm{M}}(F) \stackrel{\sim}{\to}
  \mathcal{L}(\overline{\mathcal{O}}_{\mathrm{M}}(F))$,
  elation transitivity over any field, and pairwise span / triple intersection theorems.
* `LaguerrePlane.miquelianLaguerrePlane_hasOrder`, `LaguerrePlane.instIsDualPseudoOvalMiquelian`,
  `LaguerrePlane.miquelianZModThree_isElationLaguerrePlane`,
  `LaguerrePlane.miquelianZModThree_inf_inf_lineSubspace_eq_bot`: finite order $|F|$ and
  `IsDualPseudoOval` instance over finite fields, specialized to $\mathbb{Z}/3\mathbb{Z}$.
-/

@[expose] public section

section MiquelianLaguerrePlanes

namespace LaguerrePlane

variable {F : Type*} [Field F]

/-- Linear evaluation functional $F^3 \to F$ for the classical Miquelian parabolic Laguerre plane
over a field $F$, sending $c$ to $c_0$ at $\infty$ (`Option.none`) and to
$x^2 c_0 + x c_1 + c_2$ at $x \in F$ (`Option.some`). -/
def miquelianEvalLinear : Option F → (Fin 3 → F) →ₗ[F] F
  | none => LinearMap.proj 0
  | some x => x ^ 2 • LinearMap.proj 0 + x • LinearMap.proj 1 + LinearMap.proj 2

lemma miquelianEvalLinear_def (l : Option F) :
    miquelianEvalLinear l = match l with
      | none => LinearMap.proj 0
      | some x => x ^ 2 • LinearMap.proj 0 + x • LinearMap.proj 1 + LinearMap.proj 2 := rfl

@[simp, grind =] lemma miquelianEvalLinear_none (c : Fin 3 → F) :
    miquelianEvalLinear none c = c 0 := rfl

@[simp, grind =] lemma miquelianEvalLinear_some (x : F) (c : Fin 3 → F) :
    miquelianEvalLinear (some x) c = x ^ 2 * c 0 + x * c 1 + c 2 := rfl

/-- Every Miquelian evaluation functional `LaguerrePlane.miquelianEvalLinear` is surjective. -/
lemma miquelianEvalLinear_surjective (l : Option F) :
    Function.Surjective (miquelianEvalLinear (F := F) l) := fun y ↦
  match l with
  | none => ⟨fun i ↦ if i = 0 then y else 0, rfl⟩
  | some _ => ⟨fun i ↦ if i = 2 then y else 0, by simp⟩

/-- Combined evaluation linear map $F^3 \to F^3$ at three generator lines $l_1, l_2, l_3$ in
$F \cup \{\infty\}$. -/
def miquelianEvalThree (l₁ l₂ l₃ : Option F) : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
  LinearMap.pi fun i ↦ match i with
    | 0 => miquelianEvalLinear l₁
    | 1 => miquelianEvalLinear l₂
    | 2 => miquelianEvalLinear l₃

lemma miquelianEvalThree_def (l₁ l₂ l₃ : Option F) :
    miquelianEvalThree l₁ l₂ l₃ = LinearMap.pi fun i ↦ match i with
      | 0 => miquelianEvalLinear l₁
      | 1 => miquelianEvalLinear l₂
      | 2 => miquelianEvalLinear l₃ := rfl

@[simp, grind =] lemma miquelianEvalThree_apply_zero (l₁ l₂ l₃ : Option F) (c : Fin 3 → F) :
    miquelianEvalThree l₁ l₂ l₃ c 0 = miquelianEvalLinear l₁ c := rfl

@[simp, grind =] lemma miquelianEvalThree_apply_one (l₁ l₂ l₃ : Option F) (c : Fin 3 → F) :
    miquelianEvalThree l₁ l₂ l₃ c 1 = miquelianEvalLinear l₂ c := rfl

@[simp, grind =] lemma miquelianEvalThree_apply_two (l₁ l₂ l₃ : Option F) (c : Fin 3 → F) :
    miquelianEvalThree l₁ l₂ l₃ c 2 = miquelianEvalLinear l₃ c := rfl

/-- Evaluation at three pairwise distinct generator lines in $F \cup \{\infty\}$ is injective on
$F^3$. -/
lemma miquelianEvalThree_injective {l₁ l₂ l₃ : Option F} (h₁₂ : l₁ ≠ l₂) (h₁₃ : l₁ ≠ l₃)
    (h₂₃ : l₂ ≠ l₃) : Function.Injective (miquelianEvalThree l₁ l₂ l₃) := by
  intro c₁ c₂ h; rw [← sub_eq_zero]
  have h0 : miquelianEvalThree l₁ l₂ l₃ (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
  set d := c₁ - c₂
  have hd₁ : miquelianEvalLinear l₁ d = 0 := congr_fun h0 0
  have hd₂ : miquelianEvalLinear l₂ d = 0 := congr_fun h0 1
  have hd₃ : miquelianEvalLinear l₃ d = 0 := congr_fun h0 2
  have key {x z : F} (hxz : x ≠ z) (hx : miquelianEvalLinear (some x) d = 0)
      (hz : miquelianEvalLinear (some z) d = 0) : d 0 * (x + z) + d 1 = 0 := by
    have hsub : (x - z) * (d 0 * (x + z) + d 1) = 0 := by
      simp only [miquelianEvalLinear_some] at hx hz; linear_combination hx - hz
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hxz)
  have hd : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
    rcases l₁ with _ | x₁ <;> rcases l₂ with _ | x₂ <;> rcases l₃ with _ | x₃
    · exact absurd rfl h₁₂
    · exact absurd rfl h₁₂
    · exact absurd rfl h₁₃
    · have h0' : d 0 = 0 := hd₁
      have h1' : d 1 = 0 := by simpa [h0'] using key (fun he ↦ h₂₃ (congrArg some he)) hd₂ hd₃
      simp only [miquelianEvalLinear_some, h0', h1', mul_zero, zero_add] at hd₂
      exact ⟨h0', h1', hd₂⟩
    · exact absurd rfl h₂₃
    · have h0' : d 0 = 0 := hd₂
      have h1' : d 1 = 0 := by simpa [h0'] using key (fun he ↦ h₁₃ (congrArg some he)) hd₁ hd₃
      simp only [miquelianEvalLinear_some, h0', h1', mul_zero, zero_add] at hd₁
      exact ⟨h0', h1', hd₁⟩
    · have h0' : d 0 = 0 := hd₃
      have h1' : d 1 = 0 := by simpa [h0'] using key (fun he ↦ h₁₂ (congrArg some he)) hd₁ hd₂
      simp only [miquelianEvalLinear_some, h0', h1', mul_zero, zero_add] at hd₁
      exact ⟨h0', h1', hd₁⟩
    · have k₁₂ := key (fun he ↦ h₁₂ (congrArg some he)) hd₁ hd₂
      have k₁₃ := key (fun he ↦ h₁₃ (congrArg some he)) hd₁ hd₃
      have h0sub : (x₂ - x₃) * d 0 = 0 := by linear_combination k₁₂ - k₁₃
      have h0' : d 0 = 0 :=
        (mul_eq_zero.mp h0sub).resolve_left (sub_ne_zero.mpr fun he ↦ h₂₃ (congrArg some he))
      have h1' : d 1 = 0 := by simpa [h0'] using k₁₂
      simp only [miquelianEvalLinear_some, h0', h1', mul_zero, zero_add] at hd₁
      exact ⟨h0', h1', hd₁⟩
  funext i; fin_cases i <;> simp [hd.1, hd.2.1, hd.2.2]

/-- Coordinate vector in $F^3$ associated to a generator line $l_0 \in F \cup \{\infty\}$, equal to
$(0, 0, 1)$ at $\infty$ (`Option.none`) and $(1, -2x_0, x_0^2)$ at $x_0 \in F$ (`Option.some`). -/
def miquelianTangentBasis : Option F → Fin 3 → F
  | none => fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
  | some x₀ => fun i ↦ match i with | 0 => 1 | 1 => -2 * x₀ | 2 => x₀ ^ 2

lemma miquelianTangentBasis_def (l₀ : Option F) :
    miquelianTangentBasis l₀ = match l₀ with
      | none => fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
      | some x₀ => fun i ↦ match i with | 0 => 1 | 1 => -2 * x₀ | 2 => x₀ ^ 2 := rfl

@[simp, grind =] lemma miquelianTangentBasis_none_zero :
    miquelianTangentBasis (F := F) none 0 = 0 := rfl

@[simp, grind =] lemma miquelianTangentBasis_none_one :
    miquelianTangentBasis (F := F) none 1 = 0 := rfl

@[simp, grind =] lemma miquelianTangentBasis_none_two :
    miquelianTangentBasis (F := F) none 2 = 1 := rfl

@[simp, grind =] lemma miquelianTangentBasis_some_zero (x₀ : F) :
    miquelianTangentBasis (some x₀) 0 = 1 := rfl

@[simp, grind =] lemma miquelianTangentBasis_some_one (x₀ : F) :
    miquelianTangentBasis (some x₀) 1 = -2 * x₀ := rfl

@[simp, grind =] lemma miquelianTangentBasis_some_two (x₀ : F) :
    miquelianTangentBasis (some x₀) 2 = x₀ ^ 2 := rfl

/-- `LaguerrePlane.miquelianEvalLinear` vanishes on `LaguerrePlane.miquelianTangentBasis l₀` iff
the generator line equals $l_0$. -/
lemma miquelianEvalLinear_tangentBasis_eq_zero_iff (l l₀ : Option F) :
    miquelianEvalLinear l (miquelianTangentBasis l₀) = 0 ↔ l = l₀ := by
  cases l₀ with
  | none => cases l <;> simp
  | some x₀ =>
    cases l with
    | none => simp
    | some x =>
      simp only [miquelianEvalLinear_some, miquelianTangentBasis_some_zero,
        miquelianTangentBasis_some_one, miquelianTangentBasis_some_two, Option.some.injEq]
      have hsq : x ^ 2 * 1 + x * (-2 * x₀) + x₀ ^ 2 = (x - x₀) ^ 2 := by ring
      rw [hsq, sq_eq_zero_iff, sub_eq_zero]

/-- Any vector in $F^3$ whose Miquelian evaluation vanishes uniquely at $l_0$ is a nonzero scalar
multiple of `LaguerrePlane.miquelianTangentBasis l₀`. -/
lemma miquelian_eq_smul_tangentBasis_of_unique_root {l₀ : Option F} {d : Fin 3 → F}
    (h : ∀ l, miquelianEvalLinear l d = 0 ↔ l = l₀) :
    ∃ t : F, t ≠ 0 ∧ d = t • miquelianTangentBasis l₀ := by
  cases l₀ with
  | none =>
    have hd0 : d 0 = 0 := (h none).mpr rfl
    have hd1 : d 1 = 0 := by
      by_contra h1
      have hr : miquelianEvalLinear (some (-d 2 / d 1)) d = 0 := by
        simp only [miquelianEvalLinear_some, hd0, mul_zero, zero_add]; field_simp [h1]; ring
      nomatch (h _).mp hr
    have hd2 : d 2 ≠ 0 := fun h2 ↦ nomatch (h (some 0)).mp (by simp [hd0, h2])
    refine ⟨d 2, hd2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hd0, hd1]
  | some x₀ =>
    have hd0 : d 0 ≠ 0 := fun h0 ↦ nomatch (h none).mp h0
    have hx₀ : d 0 * x₀ ^ 2 + d 1 * x₀ + d 2 = 0 := by
      simpa [mul_comm] using (h (some x₀)).mpr rfl
    have hr : miquelianEvalLinear (some (-x₀ - d 1 / d 0)) d = 0 := by
      simp only [miquelianEvalLinear_some]; field_simp [hd0]; linear_combination d 0 * hx₀
    have hreq : -x₀ - d 1 / d 0 = x₀ := Option.some.inj ((h _).mp hr)
    have hd1 : d 1 = -2 * d 0 * x₀ := by field_simp [hd0] at hreq; linear_combination -hreq
    have hd2 : d 2 = d 0 * x₀ ^ 2 := by linear_combination hx₀ - x₀ * hd1
    refine ⟨d 0, hd0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Pi.smul_apply, miquelianTangentBasis_some_one, smul_eq_mul, hd1]; ring
    · simp [hd2]

variable (F) in
/-- Classical Miquelian parabolic Laguerre plane incidence structure $\mathcal{L}_{\mathrm{M}}(F)$
over a field $F$, with points $(F \cup \{\infty\}) \times F$, generator lines $F \cup \{\infty\}$,
and parabolic circles $y = c_0 x^2 + c_1 x + c_2$ (evaluated as $c_0$ at $\infty$). -/
def miquelianLaguerrePlane : LaguerrePlane (Option F × F) (Option F) (Fin 3 → F) where
  lineSet l := { p | p.1 = l }
  circleSet c := { p | miquelianEvalLinear p.1 c = p.2 }

variable (F) in
lemma miquelianLaguerrePlane_def :
    miquelianLaguerrePlane F =
      ⟨fun l ↦ { p | p.1 = l }, fun c ↦ { p | miquelianEvalLinear p.1 c = p.2 }⟩ := rfl

@[simp, grind =] lemma mem_miquelianLaguerrePlane_lineSet {l : Option F} {p : Option F × F} :
    p ∈ (miquelianLaguerrePlane F).lineSet l ↔ p.1 = l := Iff.rfl

@[simp, grind =] lemma mem_miquelianLaguerrePlane_circleSet {c : Fin 3 → F} {p : Option F × F} :
    p ∈ (miquelianLaguerrePlane F).circleSet c ↔ miquelianEvalLinear p.1 c = p.2 := Iff.rfl

variable (F) in
/-- For every field $F$, the Miquelian parabolic incidence structure
`LaguerrePlane.miquelianLaguerrePlane` satisfies `LaguerrePlane.IsLaguerrePlane`. -/
theorem isLaguerrePlane_miquelianLaguerrePlane : (miquelianLaguerrePlane F).IsLaguerrePlane := by
  rw [(miquelianLaguerrePlane F).isLaguerrePlane_iff]
  refine ⟨fun p ↦ ⟨p.1, rfl, fun _ hl ↦ hl.symm⟩, fun c l ↦ ⟨(l, miquelianEvalLinear l c),
      ⟨rfl, rfl⟩, fun ⟨_, _⟩ ⟨hc', rfl⟩ ↦ Prod.ext rfl hc'.symm⟩,
    fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_, fun {c₀ p q} hp hnc hq ↦ ?_,
    ⟨0, (none, 1), by simp⟩, none, some 0, some 1, by simp⟩
  · have hinj := miquelianEvalThree_injective (fun h ↦ h₁₂ p₁.1 ⟨rfl, h.symm⟩)
      (fun h ↦ h₁₃ p₁.1 ⟨rfl, h.symm⟩) (fun h ↦ h₂₃ p₂.1 ⟨rfl, h.symm⟩)
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj
      (fun i ↦ match i with | 0 => p₁.2 | 1 => p₂.2 | 2 => p₃.2)
    refine ⟨c, ⟨congr_fun hc 0, congr_fun hc 1, congr_fun hc 2⟩, fun c' ⟨h₁, h₂, h₃⟩ ↦ hinj ?_⟩
    funext i; fin_cases i
    · exact h₁.trans (congr_fun hc 0).symm
    · exact h₂.trans (congr_fun hc 1).symm
    · exact h₃.trans (congr_fun hc 2).symm
  · have hl : q.1 ≠ p.1 := fun h ↦ hnc p.1 ⟨rfl, h⟩
    have htb : miquelianEvalLinear q.1 (miquelianTangentBasis p.1) ≠ 0 :=
      mt (miquelianEvalLinear_tangentBasis_eq_zero_iff q.1 p.1).mp hl
    let t₀ : F := (q.2 - miquelianEvalLinear q.1 c₀) /
      miquelianEvalLinear q.1 (miquelianTangentBasis p.1)
    have ht₀ : t₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hq)) htb
    refine ⟨c₀ + t₀ • miquelianTangentBasis p.1, ⟨?_, ?_, ?_⟩, fun c' ⟨_, hqc', htan⟩ ↦ ?_⟩
    · simp only [mem_miquelianLaguerrePlane_circleSet, map_add, map_smul, smul_eq_mul]
      rwa [(miquelianEvalLinear_tangentBasis_eq_zero_iff p.1 p.1).mpr rfl, mul_zero, add_zero]
    · simp only [mem_miquelianLaguerrePlane_circleSet, map_add, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ htb, add_sub_cancel]
    · ext ⟨l, y⟩; simp only [Set.mem_inter_iff, mem_miquelianLaguerrePlane_circleSet, map_add,
        map_smul, smul_eq_mul, Set.mem_singleton_iff, Prod.ext_iff]
      refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, ?_⟩
      · have hmul : t₀ * miquelianEvalLinear l (miquelianTangentBasis p.1) = 0 := by
          linear_combination hy₁ - hy₂
        obtain rfl : l = p.1 := (miquelianEvalLinear_tangentBasis_eq_zero_iff l p.1).mp
          ((mul_eq_zero.mp hmul).resolve_left ht₀)
        exact ⟨rfl, hy₂.symm.trans hp⟩
      · rintro ⟨rfl, rfl⟩
        rw [(miquelianEvalLinear_tangentBasis_eq_zero_iff p.1 p.1).mpr rfl, mul_zero, add_zero]
        exact ⟨hp, hp⟩
    · have hroot (l) : miquelianEvalLinear l (c' - c₀) = 0 ↔ l = p.1 := by
        have hmem := Set.ext_iff.mp htan (l, miquelianEvalLinear l c₀)
        simp only [Set.mem_inter_iff, mem_miquelianLaguerrePlane_circleSet, Set.mem_singleton_iff,
          Prod.ext_iff, and_true] at hmem; rw [map_sub, sub_eq_zero]
        exact ⟨fun heq ↦ (hmem.mp heq).1, fun hl' ↦ hmem.mpr ⟨hl', hl' ▸ hp⟩⟩
      obtain ⟨t, _, hdt⟩ := miquelian_eq_smul_tangentBasis_of_unique_root hroot
      have hc' : c' = c₀ + t • miquelianTangentBasis p.1 := eq_add_of_sub_eq' hdt
      have ht : t = t₀ := by
        have hqq : miquelianEvalLinear q.1 c' = q.2 := hqc'
        rw [hc', map_add, map_smul, smul_eq_mul] at hqq; rw [eq_div_iff htb]; linear_combination hqq
      rw [hc', ht]

variable (F) in
/-- Point-stabilizer hyperplane $\ker(\varepsilon_l) \le F^3$ defined as the kernel
`LinearMap.ker` of `LaguerrePlane.miquelianEvalLinear` at generator line $l \in F \cup \{\infty\}$
in `LaguerrePlane.miquelianLaguerrePlane`. -/
def miquelianLineSubspace (l : Option F) : Submodule F (Fin 3 → F) :=
  LinearMap.ker (miquelianEvalLinear l)

variable (F) in
lemma miquelianLineSubspace_def (l : Option F) :
    miquelianLineSubspace F l = LinearMap.ker (miquelianEvalLinear l) := rfl

@[simp, grind =] lemma mem_miquelianLineSubspace_iff {l : Option F} {c : Fin 3 → F} :
    c ∈ miquelianLineSubspace F l ↔ miquelianEvalLinear l c = 0 := Iff.rfl

variable (F) in
/-- Over any field $F$, `LaguerrePlane.miquelianLineSubspace` is injective on
$F \cup \{\infty\}$. -/
theorem miquelianLineSubspace_injective : Function.Injective (miquelianLineSubspace F) := by
  intro l₁ l₂ h
  have hm : miquelianTangentBasis l₁ ∈ miquelianLineSubspace F l₁ :=
    (miquelianEvalLinear_tangentBasis_eq_zero_iff l₁ l₁).mpr rfl
  rw [h, mem_miquelianLineSubspace_iff, miquelianEvalLinear_tangentBasis_eq_zero_iff] at hm
  exact hm.symm

variable (F) in
/-- Canonical linear equivalence between the quotient of $F^3$ modulo
`LaguerrePlane.miquelianLineSubspace` and $F$. -/
noncomputable def miquelianQuotEquiv (l : Option F) :
    ((Fin 3 → F) ⧸ miquelianLineSubspace F l) ≃ₗ[F] F :=
  LinearMap.quotKerEquivOfSurjective (miquelianEvalLinear l) (miquelianEvalLinear_surjective l)

variable (F) in
lemma miquelianQuotEquiv_def (l : Option F) : miquelianQuotEquiv F l =
    LinearMap.quotKerEquivOfSurjective (miquelianEvalLinear l)
      (miquelianEvalLinear_surjective l) := rfl

@[simp, grind =] lemma miquelianQuotEquiv_mk (l : Option F) (c : Fin 3 → F) :
    miquelianQuotEquiv F l (Submodule.Quotient.mk c) = miquelianEvalLinear l c := rfl

variable (F) in
/-- Canonical bijection between the line fiber of `LaguerrePlane.miquelianLaguerrePlane` at $l$ and
$F$. -/
def miquelianLineSetEquiv (l : Option F) : (miquelianLaguerrePlane F).lineSet l ≃ F where
  toFun p := p.1.2
  invFun y := ⟨(l, y), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)
  right_inv _ := rfl

variable (F) in
lemma miquelianLineSetEquiv_def (l : Option F) :
    (miquelianLineSetEquiv F l : (miquelianLaguerrePlane F).lineSet l → F) = fun p ↦ p.1.2 := rfl

@[simp, grind =] lemma miquelianLineSetEquiv_apply (l : Option F)
    (p : (miquelianLaguerrePlane F).lineSet l) : miquelianLineSetEquiv F l p = p.1.2 := rfl

@[simp, grind =] lemma miquelianLineSetEquiv_symm_apply (l : Option F) (y : F) :
    ((miquelianLineSetEquiv F l).symm y : Option F × F) = (l, y) := rfl

variable (F) in
/-- The Miquelian parabolic hyperplane family $\overline{\mathcal{O}}_{\mathrm{M}}(F) =
\{\ker(\varepsilon_l) \mid l \in F \cup \{\infty\}\}$ in $F^3$. -/
def miquelianDualPseudoOval : Set (Submodule F (Fin 3 → F)) :=
  Set.range (miquelianLineSubspace F)

variable (F) in
lemma miquelianDualPseudoOval_def :
    miquelianDualPseudoOval F = Set.range (miquelianLineSubspace F) := rfl

/-- Membership in `LaguerrePlane.miquelianDualPseudoOval` holds iff a subspace is one of the
parabolic hyperplanes `LaguerrePlane.miquelianLineSubspace`. -/
@[grind =] lemma mem_miquelianDualPseudoOval_iff {H : Submodule F (Fin 3 → F)} :
    H ∈ miquelianDualPseudoOval F ↔ ∃ l : Option F, miquelianLineSubspace F l = H := Iff.rfl

variable (F) in
/-- Bijection between $F \cup \{\infty\}$ and `LaguerrePlane.miquelianDualPseudoOval` given by
`LaguerrePlane.miquelianLineSubspace`. -/
noncomputable def miquelianDualPseudoOvalLineEquiv : Option F ≃ miquelianDualPseudoOval F :=
  Equiv.ofInjective (miquelianLineSubspace F) (miquelianLineSubspace_injective F)

variable (F) in
lemma miquelianDualPseudoOvalLineEquiv_def : miquelianDualPseudoOvalLineEquiv F =
    Equiv.ofInjective (miquelianLineSubspace F) (miquelianLineSubspace_injective F) := rfl

@[simp, grind =] lemma coe_miquelianDualPseudoOvalLineEquiv_apply (l : Option F) :
    (miquelianDualPseudoOvalLineEquiv F l : Submodule F (Fin 3 → F)) =
      miquelianLineSubspace F l := rfl

variable (F) in
/-- Point bijection between `Option F × F` and `DualPseudoOvalPoint (miquelianDualPseudoOval F)`. -/
noncomputable def miquelianDualPseudoOvalPointEquiv :
    Option F × F ≃ DualPseudoOvalPoint (miquelianDualPseudoOval F) :=
  (Equiv.sigmaEquivProd (Option F) F).symm.trans <|
    Equiv.sigmaCongr (miquelianDualPseudoOvalLineEquiv F) fun l ↦
      (miquelianQuotEquiv F l).symm.toEquiv

variable (F) in
lemma miquelianDualPseudoOvalPointEquiv_def : miquelianDualPseudoOvalPointEquiv F =
    ((Equiv.sigmaEquivProd (Option F) F).symm.trans <|
      Equiv.sigmaCongr (miquelianDualPseudoOvalLineEquiv F) fun l ↦
        (miquelianQuotEquiv F l).symm.toEquiv) := rfl

@[simp, grind =] lemma miquelianDualPseudoOvalPointEquiv_apply (p : Option F × F) :
    miquelianDualPseudoOvalPointEquiv F p =
      ⟨miquelianDualPseudoOvalLineEquiv F p.1, (miquelianQuotEquiv F p.1).symm p.2⟩ := rfl

variable (F) in
/-- Canonical `LaguerrePlane.Iso` between `LaguerrePlane.miquelianLaguerrePlane` and
`LaguerrePlane.dualPseudoOvalLaguerrePlane` of `LaguerrePlane.miquelianDualPseudoOval`. -/
@[simps] noncomputable def miquelianDualPseudoOvalIso :
    (miquelianLaguerrePlane F).Iso (dualPseudoOvalLaguerrePlane (miquelianDualPseudoOval F)) where
  pointEquiv := miquelianDualPseudoOvalPointEquiv F
  lineEquiv := miquelianDualPseudoOvalLineEquiv F
  circleEquiv := Equiv.refl (Fin 3 → F)

variable (F) in
lemma miquelianDualPseudoOvalIso_def : miquelianDualPseudoOvalIso F =
    ⟨miquelianDualPseudoOvalPointEquiv F, miquelianDualPseudoOvalLineEquiv F,
      Equiv.refl (Fin 3 → F)⟩ := rfl

variable (F) in
/-- `LaguerrePlane.miquelianDualPseudoOvalIso` is an incidence-preserving `LaguerrePlane.IsIso`
isomorphism over every field $F$. -/
theorem isIso_miquelianDualPseudoOvalIso :
    (miquelianLaguerrePlane F).IsIso (dualPseudoOvalLaguerrePlane (miquelianDualPseudoOval F))
      (miquelianDualPseudoOvalIso F) := by
  refine ⟨fun ⟨l', y⟩ l ↦ by simp, fun ⟨l, y⟩ c ↦ ?_⟩
  simp only [dualPseudoOvalLaguerrePlane_circleSet, mem_dualPseudoOvalCircleSet_iff,
    miquelianDualPseudoOvalIso_pointEquiv, miquelianDualPseudoOvalIso_circleEquiv,
    miquelianDualPseudoOvalPointEquiv_apply, Equiv.refl_apply, mem_miquelianLaguerrePlane_circleSet]
  change (miquelianLineSubspace F l).mkQ c = (miquelianQuotEquiv F l).symm y ↔
    miquelianEvalLinear l c = y
  rw [(miquelianQuotEquiv F l).eq_symm_apply, Submodule.mkQ_apply, miquelianQuotEquiv_mk]

variable (F) in
/-- Over every field $F$, the classical Miquelian parabolic Laguerre plane
`LaguerrePlane.miquelianLaguerrePlane` satisfies `LaguerrePlane.IsElationLaguerrePlane`. -/
theorem isElationLaguerrePlane_miquelianLaguerrePlane :
    (miquelianLaguerrePlane F).IsElationLaguerrePlane :=
  ((miquelianDualPseudoOvalIso F).isElationLaguerrePlane_iff
    (isIso_miquelianDualPseudoOvalIso F)).mpr
      (isElationLaguerrePlane_dualPseudoOvalLaguerrePlane (miquelianDualPseudoOval F))

/-- Over any field $F$, any three pairwise distinct generator lines in $F \cup \{\infty\}$ have
trivial triple intersection of `LaguerrePlane.miquelianLineSubspace`. -/
theorem miquelianLineSubspace_inf_inf_eq_bot {l₁ l₂ l₃ : Option F} (h₁₂ : l₁ ≠ l₂)
    (h₁₃ : l₁ ≠ l₃) (h₂₃ : l₂ ≠ l₃) :
    miquelianLineSubspace F l₁ ⊓ miquelianLineSubspace F l₂ ⊓ miquelianLineSubspace F l₃ = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨⟨hc₁, hc₂⟩, hc₃⟩
  refine miquelianEvalThree_injective h₁₂ h₁₃ h₂₃ ?_
  rw [map_zero]
  funext i; fin_cases i
  · simpa using hc₁
  · simpa using hc₂
  · simpa using hc₃

/-- Over any field $F$, any two distinct generator lines $l_1 \neq l_2$ in $F \cup \{\infty\}$
have `LaguerrePlane.miquelianLineSubspace` spanning $F^3$. -/
theorem miquelianLineSubspace_sup_eq_top {l₁ l₂ : Option F} (h₁₂ : l₁ ≠ l₂) :
    miquelianLineSubspace F l₁ ⊔ miquelianLineSubspace F l₂ = ⊤ := by
  rw [eq_top_iff]; intro v _
  have htb : miquelianEvalLinear l₂ (miquelianTangentBasis l₁) ≠ 0 :=
    mt (miquelianEvalLinear_tangentBasis_eq_zero_iff l₂ l₁).mp h₁₂.symm
  let t : F := miquelianEvalLinear l₂ v / miquelianEvalLinear l₂ (miquelianTangentBasis l₁)
  have hw₁ : t • miquelianTangentBasis l₁ ∈ miquelianLineSubspace F l₁ := by
    simp [(miquelianEvalLinear_tangentBasis_eq_zero_iff l₁ l₁).mpr rfl]
  have hw₂ : v - t • miquelianTangentBasis l₁ ∈ miquelianLineSubspace F l₂ := by
    simp [t, div_mul_cancel₀ _ htb]
  have hv : v = t • miquelianTangentBasis l₁ + (v - t • miquelianTangentBasis l₁) := by abel
  rw [hv]; exact add_mem (Submodule.mem_sup_left hw₁) (Submodule.mem_sup_right hw₂)

end LaguerrePlane

end MiquelianLaguerrePlanes

section FiniteMiquelianModels

namespace LaguerrePlane

variable (F : Type*) [Field F] [Finite F]

/-- Every finite classical Miquelian parabolic Laguerre plane
`LaguerrePlane.miquelianLaguerrePlane` has order $|F|$ (`Nat.card`). -/
theorem miquelianLaguerrePlane_hasOrder : (miquelianLaguerrePlane F).HasOrder (Nat.card F) := by
  cases nonempty_fintype F
  rw [(miquelianLaguerrePlane F).hasOrder_iff]
  refine ⟨fun c ↦ ?_,
    by have := Fintype.one_lt_card (α := F); simp only [Nat.card_eq_fintype_card]; omega⟩
  let e : (miquelianLaguerrePlane F).circleSet c ≃ Option F :=
    ⟨fun p ↦ p.1.1, fun l ↦ ⟨(l, miquelianEvalLinear l c), rfl⟩,
     fun ⟨⟨l, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h), fun _ ↦ rfl⟩
  rw [Nat.card_congr e]; simp [Nat.card_eq_fintype_card]

/-- Over any finite field $F$, `LaguerrePlane.miquelianDualPseudoOval` is a dual pseudo-oval of
parameter $1$ in $F^3$. -/
instance instIsDualPseudoOvalMiquelian : IsDualPseudoOval F 1 (miquelianDualPseudoOval F) := by
  refine isDualPseudoOval_of_isLaguerrePlane Nat.zero_lt_one (by simp) ?_
    ((isIso_miquelianDualPseudoOvalIso F).isLaguerrePlane_of_isIso
      (isLaguerrePlane_miquelianLaguerrePlane F)) ?_
  · rintro _ ⟨l, rfl⟩
    have hq : Module.finrank F ((Fin 3 → F) ⧸ miquelianLineSubspace F l) = 1 :=
      (miquelianQuotEquiv F l).finrank_eq.trans (Module.finrank_self F)
    have hsum := (miquelianLineSubspace F l).finrank_quotient_add_finrank
    have hV : Module.finrank F (Fin 3 → F) = 3 := by simp
    exact Nat.add_left_cancel (hsum.trans (by rw [hq, hV]))
  · rw [(dualPseudoOvalLaguerrePlane (miquelianDualPseudoOval F)).hasOrder_iff]
    obtain ⟨hc, hs⟩ :=
      (miquelianLaguerrePlane F).hasOrder_iff.mp (miquelianLaguerrePlane_hasOrder F)
    refine ⟨fun c ↦ ?_, by simpa using hs⟩
    let ec : (miquelianLaguerrePlane F).circleSet
          ((miquelianDualPseudoOvalIso F).circleEquiv.symm c) ≃
        (dualPseudoOvalLaguerrePlane (miquelianDualPseudoOval F)).circleSet c :=
      (miquelianDualPseudoOvalIso F).pointEquiv.subtypeEquiv fun p ↦ by
        have hm := (isIso_miquelianDualPseudoOvalIso F).mem_circleSet_iff p
          ((miquelianDualPseudoOvalIso F).circleEquiv.symm c)
        rw [(miquelianDualPseudoOvalIso F).circleEquiv.apply_symm_apply] at hm
        exact hm.symm
    rw [← Nat.card_congr ec, hc]; simp

end LaguerrePlane

end FiniteMiquelianModels

section MiquelianZModThreeModel

namespace LaguerrePlane

/-- Over $\mathbb{Z}/3\mathbb{Z}$ (of odd characteristic $3 \neq 2$), the classical Miquelian
parabolic Laguerre plane satisfies `LaguerrePlane.IsElationLaguerrePlane`. -/
theorem miquelianZModThree_isElationLaguerrePlane :
    (miquelianLaguerrePlane (ZMod 3)).IsElationLaguerrePlane :=
  isElationLaguerrePlane_miquelianLaguerrePlane (ZMod 3)

/-- Over $\mathbb{Z}/3\mathbb{Z}$, the three generator subspaces at $\infty$, $0$, and $1$ in
`LaguerrePlane.miquelianDualPseudoOval` have trivial triple intersection. -/
theorem miquelianZModThree_inf_inf_lineSubspace_eq_bot :
    miquelianLineSubspace (ZMod 3) none ⊓ miquelianLineSubspace (ZMod 3) (some 0) ⊓
      miquelianLineSubspace (ZMod 3) (some 1) = ⊥ :=
  miquelianLineSubspace_inf_inf_eq_bot (by decide) (by decide) (by decide)

end LaguerrePlane

end MiquelianZModThreeModel
