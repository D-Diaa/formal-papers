module

public import PaperLib.SetTheory.Ordinal.Hyperexponential

/-!
# Stabilized Iteration, Indecomposable Hyperlogarithms, and the Hyperlogarithm Hierarchy

This module constructs stabilized finite-list iteration `Ordinal.hyperlogStabilize`, the
indecomposable hyperlogarithms `Ordinal.hyperlogPrime` ($\tilde{\ell}_\gamma(\alpha) =
\ell^{\omega^\gamma} \alpha$), and the transfinite hyperlogarithm hierarchy `Ordinal.hyperlog`
($\langle \ell^\xi \rangle_{\xi \in \mathrm{On}}$), establishing their Veblen inversion,
lower-index and right-addition absorption, contravariant index-addition composition
$\ell^{\alpha + \beta} = \ell^\beta \circ \ell^\alpha$, index antitonicity, and left-inverse and
order relations with `Ordinal.hyperexp`.

## Main declarations

- `Ordinal.hyperlogStabilize`, `Ordinal.exists_foldr_eq_hyperlogStabilize`,
  `Ordinal.hyperlogStabilize_fp`: the stabilized value of applying finite sequences from a family
  $\langle f_\delta \rangle_{\delta < \gamma}$ to an ordinal $\alpha$, attainment by a finite list,
  and simultaneous fixed-point invariance for non-expansive families.
- `Ordinal.hyperlogPrime`, `Ordinal.veblenWith_baseHyperexp_hyperlogPrime`,
  `Ordinal.hyperlogPrime_veblenWith_baseHyperexp`, `Ordinal.hyperlogPrime_comp_of_lt`,
  `Ordinal.hyperlogPrime_add_right`: the indecomposable hyperlogarithm
  $\tilde{\ell}_\gamma(\alpha) = \ell^{\omega^\gamma} \alpha$, its Veblen inversion and order
  properties over `Ordinal.baseHyperexp`, and absorption of lower indices and right addition.
- `Ordinal.hyperlog`, `Ordinal.hyperlog_add`, `Ordinal.hyperlog_add_right`,
  `Ordinal.hyperlog_anti_left`: the transfinite hyperlogarithm $\ell^\xi \alpha$, contravariant
  additive index composition $\ell^{\alpha + \beta} = \ell^\beta \circ \ell^\alpha$, right-addition
  absorption $\ell^\alpha(\gamma + \delta) = \ell^\alpha \delta$, and antitonicity in the index.
- `Ordinal.hyperlog_hyperexp_self`, `Ordinal.hyperlog_hyperexp_eq_hyperexp_sub`,
  `Ordinal.hyperlog_hyperexp_of_lt`, `Ordinal.hyperlog_hyperexp_of_le`,
  `Ordinal.hyperlog_lt_of_lt_hyperexp`, `Ordinal.hyperexp_le_of_le_hyperlog`,
  `Ordinal.hyperexp_lt_of_lt_hyperlog`: left-inverse, difference-index, and Galois-type order laws
  relating $\ell^\xi$ and $e^\xi$.
-/

public section

namespace Ordinal

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

/-- Auxiliary list lemma: right-folding a replicated list of length $n$ with a family $f$ at index
$x$ applies $f(x)$ $n$ times to $a$. -/
theorem foldr_replicate {ι α : Type*} (f : ι → α → α) (x : ι) (n : ℕ) (a : α) :
    List.foldr f a (List.replicate n x) = (f x)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, ← Function.iterate_succ_apply' (f x) n a]

/-- The stabilized value $\mathrm{stab}_\gamma(f, \alpha)$ obtained by taking the infimum of
right-folded compositions of finite lists of functions from a family
$f : \mathrm{Set.Iio}\;\gamma \to \mathrm{Ordinal} \to \mathrm{Ordinal}$ applied to $\alpha$. -/
noncomputable def hyperlogStabilize (γ : Ordinal.{u})
    (f : Set.Iio γ → Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) : Ordinal.{u} :=
  ⨅ l : List (Set.Iio γ), List.foldr f α l

/-- Unfolding identity for `Ordinal.hyperlogStabilize`. -/
theorem hyperlogStabilize_def (γ : Ordinal.{u})
    (f : Set.Iio γ → Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) :
    hyperlogStabilize γ f α = ⨅ l : List (Set.Iio γ), List.foldr f α l := by
  rw [hyperlogStabilize]

/-- For any finite list $l$ of indices below $\gamma$, `Ordinal.hyperlogStabilize γ f α` is bounded
above by `List.foldr f α l`. -/
theorem hyperlogStabilize_le_foldr (γ : Ordinal.{u})
    (f : Set.Iio γ → Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) (l : List (Set.Iio γ)) :
    hyperlogStabilize γ f α ≤ List.foldr f α l :=
  csInf_le' (Set.mem_range_self l)

/-- For any ordinal $\gamma$, family $f$, and ordinal $\alpha$,
`Ordinal.hyperlogStabilize γ f α ≤ α`. -/
theorem hyperlogStabilize_le_self (γ : Ordinal.{u})
    (f : Set.Iio γ → Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) :
    hyperlogStabilize γ f α ≤ α :=
  hyperlogStabilize_le_foldr γ f α []

/-- There exists a finite list $l$ of indices below $\gamma$ whose right fold attains
`Ordinal.hyperlogStabilize γ f α`. -/
theorem exists_foldr_eq_hyperlogStabilize (γ : Ordinal.{u})
    (f : Set.Iio γ → Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) :
    ∃ l : List (Set.Iio γ), List.foldr f α l = hyperlogStabilize γ f α :=
  Set.mem_range.1 (csInf_mem (Set.range_nonempty _))

/-- If every function $f_\delta$ ($\delta < \gamma$) in the family is non-expansive
($f_\delta(x) \le x$ for all $x$), then every $f_\delta$ fixes
`Ordinal.hyperlogStabilize γ f α`. -/
theorem hyperlogStabilize_fp (γ : Ordinal.{u})
    (f : Set.Iio γ → Ordinal.{u} → Ordinal.{u})
    (hf : ∀ δ : Set.Iio γ, ∀ x, f δ x ≤ x) (α : Ordinal.{u}) (δ : Set.Iio γ) :
    f δ (hyperlogStabilize γ f α) = hyperlogStabilize γ f α := by
  apply le_antisymm (hf δ _)
  obtain ⟨l, hl⟩ := exists_foldr_eq_hyperlogStabilize γ f α
  simpa [hl] using hyperlogStabilize_le_foldr γ f α (δ :: l)

/-- The indecomposable hyperlogarithm $\tilde{\ell}_\gamma(\alpha)$ (corresponding to
$\ell^{\omega^\gamma} \alpha$), equal to `Ordinal.endLog α` at $\gamma = 0$ and to the least $\eta$
whose $\gamma$-th Veblen value over `Ordinal.baseHyperexp` bounds the stabilized value of $\alpha$
under lower `hyperlogPrime`s when $\gamma \ne 0$. -/
noncomputable def hyperlogPrime (γ α : Ordinal.{u}) : Ordinal.{u} :=
  if γ = 0 then endLog α
  else
    sInf {η : Ordinal.{u} |
      hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α ≤ veblenWith baseHyperexp γ η}
termination_by γ
decreasing_by exact δ.2

/-- Unfolding identity for `Ordinal.hyperlogPrime`. -/
theorem hyperlogPrime_def (γ α : Ordinal.{u}) :
    hyperlogPrime γ α =
      if γ = 0 then endLog α
      else
        sInf {η : Ordinal.{u} |
          hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α ≤ veblenWith baseHyperexp γ η} := by
  rw [hyperlogPrime]

/-- At exponent $\gamma = 0$, `Ordinal.hyperlogPrime 0` coincides with the end-logarithm
`Ordinal.endLog`. -/
@[simp, grind =]
theorem hyperlogPrime_zero (α : Ordinal.{u}) : hyperlogPrime 0 α = endLog α := by
  rw [hyperlogPrime, ite_eq_left rfl]

/-- Recursive unfolding of `Ordinal.hyperlogPrime` at a nonzero exponent $\gamma \ne 0$. -/
theorem hyperlogPrime_of_ne_zero {γ : Ordinal.{u}} (hγ : γ ≠ 0) (α : Ordinal.{u}) :
    hyperlogPrime γ α =
      sInf {η : Ordinal.{u} |
        hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α ≤ veblenWith baseHyperexp γ η} := by
  rw [hyperlogPrime, ite_eq_right hγ]

/-- Every indecomposable hyperlogarithm is non-expansive:
$\tilde{\ell}_\gamma(\alpha) \le \alpha$. -/
theorem hyperlogPrime_le_self (γ α : Ordinal.{u}) : hyperlogPrime γ α ≤ α := by
  obtain rfl | hγ := eq_or_ne γ 0
  · rw [hyperlogPrime_zero]
    exact endLog_le_self α
  · rw [hyperlogPrime_of_ne_zero hγ]
    refine (csInf_le' ?_).trans (hyperlogStabilize_le_self γ (fun δ ↦ hyperlogPrime δ.1) α)
    exact right_le_veblenWith isNormal_baseHyperexp γ _

/-- The end-logarithm is a left inverse to the base hyperexponential: $\ell(e(\beta)) = \beta$. -/
@[simp, grind =]
theorem endLog_baseHyperexp (β : Ordinal.{u}) : endLog (baseHyperexp β) = β := by
  obtain rfl | hβ := eq_or_ne β 0
  · simp
  · rw [baseHyperexp_of_ne_zero hβ, endLog_omega0_opow]

/-- Whenever $\alpha < e(\beta)$, we have $\ell \alpha < \beta$. -/
theorem endLog_lt_of_lt_baseHyperexp {α β : Ordinal.{u}} (h : α < baseHyperexp β) :
    endLog α < β := by
  obtain rfl | hβ := eq_or_ne β 0
  · simp at h
  · rw [baseHyperexp_of_ne_zero hβ] at h
    obtain rfl | hα := eq_zero_or_pos α
    · simpa using pos_iff_ne_zero.2 hβ
    · exact ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt).1
        ((omega0_opow_endLog_le hα).trans_lt h)

private lemma hyperlogPrime_properties (γ : Ordinal.{u}) :
    (γ ≠ 0 → ∀ α : Ordinal.{u},
      veblenWith baseHyperexp γ (hyperlogPrime γ α) =
        hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α) ∧
    (∀ β : Ordinal.{u}, hyperlogPrime γ (veblenWith baseHyperexp γ β) = β) ∧
    (∀ α β : Ordinal.{u}, α < veblenWith baseHyperexp γ β → hyperlogPrime γ α < β) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    obtain rfl | hγ := eq_or_ne γ 0
    · refine ⟨fun h ↦ absurd rfl h, fun β ↦ ?_, fun α β h ↦ ?_⟩
      · simp
      · rw [veblenWith_zero] at h
        simpa using endLog_lt_of_lt_baseHyperexp h
    · have h1 : ∀ α : Ordinal.{u},
          veblenWith baseHyperexp γ (hyperlogPrime γ α) =
            hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α := by
        intro α
        set ζ := hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α
        have hmem : ζ ∈ Set.range (veblenWith baseHyperexp γ) := by
          rw [mem_range_veblenWith isNormal_baseHyperexp hγ]
          intro δ hδ
          apply le_antisymm _ (right_le_veblenWith isNormal_baseHyperexp δ ζ)
          by_contra! hlt
          have hfp := hyperlogStabilize_fp γ (fun x : Set.Iio γ ↦ hyperlogPrime x.1)
            (fun x y ↦ hyperlogPrime_le_self x.1 y) α ⟨δ, hδ⟩
          exact ((ih δ hδ).2.2 ζ ζ hlt).ne hfp
        obtain ⟨η₀, hη₀⟩ := hmem
        have hset : {η : Ordinal.{u} | ζ ≤ veblenWith baseHyperexp γ η} = Set.Ici η₀ := by
          ext η
          simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← hη₀,
            veblenWith_le_veblenWith_iff_right isNormal_baseHyperexp]
        have hsInf : sInf (Set.Ici η₀) = η₀ :=
          le_antisymm (csInf_le' (Set.mem_Ici.2 le_rfl))
            (le_csInf ⟨η₀, Set.mem_Ici.2 le_rfl⟩ fun _ h ↦ h)
        rw [hyperlogPrime_of_ne_zero hγ, hset, hsInf, hη₀]
      refine ⟨fun _ ↦ h1, fun β ↦ ?_, fun α β h ↦ ?_⟩
      · apply veblenWith_injective isNormal_baseHyperexp γ
        rw [h1]
        have hfix : ∀ δ : Set.Iio γ,
            hyperlogPrime δ.1 (veblenWith baseHyperexp γ β) = veblenWith baseHyperexp γ β := by
          intro δ
          conv_lhs => rw [← veblenWith_veblenWith_of_lt isNormal_baseHyperexp δ.2 β]
          exact (ih δ.1 δ.2).2.1 _
        apply le_antisymm (hyperlogStabilize_le_self _ _ _)
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨l, rfl⟩
        exact (List.foldr_fixed' hfix l).ge
      · rw [← veblenWith_lt_veblenWith_iff_right isNormal_baseHyperexp (o := γ), h1]
        exact (hyperlogStabilize_le_self _ _ _).trans_lt h

/-- For any nonzero exponent $\gamma \ne 0$ and any ordinal $\alpha$, applying
`veblenWith baseHyperexp γ` to `hyperlogPrime γ α` recovers the stabilized value of $\alpha$ under
`hyperlogPrime δ` for $\delta < \gamma$. -/
theorem veblenWith_baseHyperexp_hyperlogPrime {γ : Ordinal.{u}} (hγ : γ ≠ 0) (α : Ordinal.{u}) :
    veblenWith baseHyperexp γ (hyperlogPrime γ α) =
      hyperlogStabilize γ (fun δ ↦ hyperlogPrime δ.1) α :=
  (hyperlogPrime_properties γ).1 hγ α

/-- For all ordinals $\gamma$ and $\beta$, `Ordinal.hyperlogPrime γ` is a left inverse to
`veblenWith baseHyperexp γ`. -/
@[simp, grind =]
theorem hyperlogPrime_veblenWith_baseHyperexp (γ β : Ordinal.{u}) :
    hyperlogPrime γ (veblenWith baseHyperexp γ β) = β :=
  (hyperlogPrime_properties γ).2.1 β

/-- Whenever $\alpha < \varphi_e(\gamma, \beta)$, we have $\tilde{\ell}_\gamma(\alpha) < \beta$. -/
theorem hyperlogPrime_lt_of_lt_veblenWith_baseHyperexp {γ α β : Ordinal.{u}}
    (h : α < veblenWith baseHyperexp γ β) : hyperlogPrime γ α < β :=
  (hyperlogPrime_properties γ).2.2 α β h

/-- For every ordinal $\gamma$, $\tilde{\ell}_\gamma(0) = 0$. -/
@[simp, grind =]
theorem hyperlogPrime_zero_right (γ : Ordinal.{u}) : hyperlogPrime γ 0 = 0 := by
  simpa using hyperlogPrime_veblenWith_baseHyperexp γ 0

/-- If a linear-order-indexed family $f$ satisfies $f_\mu(f_\delta(x)) = f_\mu(x)$ for all
$\delta < \mu$ and all elements of a list $l$ are at most $\mu$, then for any $m \in \mathbb{N}$
and ordinal $\alpha$, applying $(f_\mu)^{[m+1]}$ to `List.foldr f α l` reduces to
$(f_\mu)^{[k+1]}(\alpha)$ for some $k \in \mathbb{N}$. -/
theorem exists_iterate_eq_foldr {ι : Type*} [LinearOrder ι]
    (f : ι → Ordinal.{u} → Ordinal.{u}) (μ : ι)
    (habs : ∀ δ < μ, ∀ x, f μ (f δ x) = f μ x)
    (l : List ι) (hl : ∀ η ∈ l, η ≤ μ) (m : ℕ) (α : Ordinal.{u}) :
    ∃ k : ℕ, (f μ)^[m + 1] (List.foldr f α l) = (f μ)^[k + 1] α := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons η l ih =>
    have hη : η ≤ μ := hl η List.mem_cons_self
    have hl' : ∀ δ ∈ l, δ ≤ μ := fun δ hδ ↦ hl δ (List.mem_cons_of_mem η hδ)
    obtain rfl | hlt := hη.eq_or_lt
    · obtain ⟨k, hk⟩ := ih hl' (m + 1)
      refine ⟨k, ?_⟩
      simpa [List.foldr, Function.iterate_succ_apply] using hk
    · obtain ⟨k, hk⟩ := ih hl' m
      refine ⟨k, ?_⟩
      rw [List.foldr, Function.iterate_succ_apply, habs η hlt, ← Function.iterate_succ_apply, hk]

/-- Auxiliary list lemma: in any linear order, the base value $x_0$ is bounded above by
`l.foldr max x₀` for every list $l$. -/
theorem le_foldr_max_left {ι : Type*} [LinearOrder ι] (x₀ : ι) (l : List ι) :
    x₀ ≤ l.foldr max x₀ := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact ih.trans (le_max_right a _)

/-- Auxiliary list lemma: in any linear order, every member $a \in l$ is bounded above by
`l.foldr max x₀` for any base value $x_0$. -/
theorem le_foldr_max_of_mem {ι : Type*} [LinearOrder ι] (x₀ : ι) {l : List ι} {a : ι}
    (ha : a ∈ l) : a ≤ l.foldr max x₀ := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact le_max_left a _
    · exact (ih ha').trans (le_max_right b _)

/-- Whenever $\delta < \gamma$, `Ordinal.hyperlogPrime γ` absorbs `Ordinal.hyperlogPrime δ` on the
right: $\tilde{\ell}_\gamma(\tilde{\ell}_\delta(\alpha)) = \tilde{\ell}_\gamma(\alpha)$. -/
theorem hyperlogPrime_comp_of_lt {δ γ : Ordinal.{u}} (h : δ < γ) (α : Ordinal.{u}) :
    hyperlogPrime γ (hyperlogPrime δ α) = hyperlogPrime γ α := by
  induction γ using WellFoundedLT.induction generalizing δ α with
  | ind γ ih =>
    have hγ : γ ≠ 0 := (zero_le.trans_lt h).ne'
    set f : Set.Iio γ → Ordinal.{u} → Ordinal.{u} := fun x ↦ hyperlogPrime x.1
    let d : Set.Iio γ := ⟨δ, h⟩
    suffices hstab : hyperlogStabilize γ f (f d α) = hyperlogStabilize γ f α by
      rw [hyperlogPrime_of_ne_zero hγ, hyperlogPrime_of_ne_zero hγ, hstab]
    apply le_antisymm
    · obtain ⟨l₀, hl₀⟩ := exists_foldr_eq_hyperlogStabilize γ f α
      let μ : Set.Iio γ := l₀.foldr max d
      have hδμ : d ≤ μ := le_foldr_max_left d l₀
      have hl₀μ : ∀ η ∈ l₀, η ≤ μ := fun _ hη ↦ le_foldr_max_of_mem d hη
      have habs : ∀ η < μ, ∀ x, f μ (f η x) = f μ x :=
        fun η hη x ↦ ih μ.1 μ.2 hη x
      obtain ⟨k, hk⟩ := exists_iterate_eq_foldr f μ habs l₀ hl₀μ 0 α
      have hfp : (f μ)^[0 + 1] (List.foldr f α l₀) = hyperlogStabilize γ f α := by
        simpa [hl₀] using hyperlogStabilize_fp γ f (fun x y ↦ hyperlogPrime_le_self x.1 y) α μ
      rw [← hfp, hk]
      obtain heq | hlt := hδμ.eq_or_lt
      · rw [← heq]
        have hrep : (f d)^[k + 1] α =
            List.foldr f (f d α) (List.replicate k d) := by
          rw [foldr_replicate, Function.iterate_succ_apply]
        rw [hrep]
        exact hyperlogStabilize_le_foldr γ f (f d α) _
      · have hrep : (f μ)^[k + 1] α =
            List.foldr f (f d α) (List.replicate (k + 1) μ) := by
          rw [foldr_replicate, Function.iterate_succ_apply (f μ) k (f d α), habs d hlt,
            ← Function.iterate_succ_apply]
        rw [hrep]
        exact hyperlogStabilize_le_foldr γ f (f d α) _
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨l, rfl⟩
      simpa only [List.foldr_append, List.foldr] using
        hyperlogStabilize_le_foldr γ f α (l ++ [d])

/-- For any ordinals $\gamma, \alpha$ and any positive ordinal $\beta > 0$,
$\tilde{\ell}_\gamma(\alpha + \beta) = \tilde{\ell}_\gamma(\beta)$. -/
theorem hyperlogPrime_add_right (γ α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β) :
    hyperlogPrime γ (α + β) = hyperlogPrime γ β := by
  obtain rfl | hγ := eq_zero_or_pos γ
  · simpa using endLog_add hβ
  · calc hyperlogPrime γ (α + β)
        = hyperlogPrime γ (hyperlogPrime 0 (α + β)) := (hyperlogPrime_comp_of_lt hγ (α + β)).symm
      _ = hyperlogPrime γ (hyperlogPrime 0 β) := by
        rw [hyperlogPrime_zero, hyperlogPrime_zero, endLog_add hβ]
      _ = hyperlogPrime γ β := hyperlogPrime_comp_of_lt hγ β

/-- The transfinite hyperlogarithm hierarchy $\langle \ell^\xi \rangle_{\xi \in \mathrm{On}}$,
where $\ell^0$ is the identity, $\ell^{\omega^\gamma}$ coincides with `Ordinal.hyperlogPrime γ`,
and $\ell^{\alpha + \beta} = \ell^\beta \circ \ell^\alpha$. -/
noncomputable def hyperlog (ξ α : Ordinal.{u}) : Ordinal.{u} :=
  if ξ = 0 then α
  else hyperlog (ξ - ω ^ log ω ξ) (hyperlogPrime (log ω ξ) α)
termination_by ξ
decreasing_by
  rename_i hξ
  exact sub_omega0_opow_log_lt hξ

/-- Unfolding identity for `Ordinal.hyperlog`. -/
theorem hyperlog_def (ξ α : Ordinal.{u}) :
    hyperlog ξ α =
      if ξ = 0 then α
      else hyperlog (ξ - ω ^ log ω ξ) (hyperlogPrime (log ω ξ) α) := by
  rw [hyperlog]

/-- The $0$-th hyperlogarithm $\ell^0$ is the identity function: $\ell^0 \alpha = \alpha$. -/
@[simp, grind =]
theorem hyperlog_zero (α : Ordinal.{u}) : hyperlog 0 α = α := by
  rw [hyperlog, ite_eq_left rfl]

/-- Recursive unfolding of `Ordinal.hyperlog` at a nonzero index $\xi \ne 0$. -/
theorem hyperlog_of_ne_zero {ξ : Ordinal.{u}} (hξ : ξ ≠ 0) (α : Ordinal.{u}) :
    hyperlog ξ α = hyperlog (ξ - ω ^ log ω ξ) (hyperlogPrime (log ω ξ) α) := by
  rw [hyperlog, ite_eq_right hξ]

/-- At an additively indecomposable index $\omega^\gamma$, `Ordinal.hyperlog (ω ^ γ)` coincides
with `Ordinal.hyperlogPrime γ`. -/
@[simp, grind =]
theorem hyperlog_omega0_opow (γ α : Ordinal.{u}) :
    hyperlog (ω ^ γ) α = hyperlogPrime γ α := by
  rw [hyperlog_of_ne_zero (opow_ne_zero γ omega0_ne_zero), log_opow one_lt_omega0,
    Ordinal.sub_self, hyperlog_zero]

/-- At index $1$, $\ell^1$ coincides with the end-logarithm `Ordinal.endLog`. -/
@[simp, grind =]
theorem hyperlog_one (α : Ordinal.{u}) : hyperlog 1 α = endLog α := by
  simpa using hyperlog_omega0_opow 0 α

/-- For every ordinal $\xi$, $\ell^\xi 0 = 0$. -/
@[simp, grind =]
theorem hyperlog_zero_right (ξ : Ordinal.{u}) : hyperlog ξ 0 = 0 := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    obtain rfl | hξ := eq_or_ne ξ 0
    · simp
    · rw [hyperlog_of_ne_zero hξ, hyperlogPrime_zero_right, ih _ (sub_omega0_opow_log_lt hξ)]

/-- Every hyperlogarithm $\ell^\xi$ is non-expansive: $\ell^\xi \alpha \le \alpha$. -/
theorem hyperlog_le_self (ξ α : Ordinal.{u}) : hyperlog ξ α ≤ α := by
  induction ξ using WellFoundedLT.induction generalizing α with
  | ind ξ ih =>
    obtain rfl | hξ := eq_or_ne ξ 0
    · simp
    · rw [hyperlog_of_ne_zero hξ]
      exact (ih _ (sub_omega0_opow_log_lt hξ) _).trans (hyperlogPrime_le_self _ α)

/-- If $\alpha < \omega^\gamma$, then `Ordinal.hyperlogPrime γ` absorbs `Ordinal.hyperlog α` on the
right. -/
theorem hyperlogPrime_hyperlog_of_lt {α γ : Ordinal.{u}} (hα : α < ω ^ γ) (ξ : Ordinal.{u}) :
    hyperlogPrime γ (hyperlog α ξ) = hyperlogPrime γ ξ := by
  induction α using WellFoundedLT.induction generalizing ξ with
  | ind α ih =>
    obtain rfl | hα0 := eq_or_ne α 0
    · simp
    · have hlog : log ω α < γ := (lt_opow_iff_log_lt one_lt_omega0 hα0).1 hα
      have hsub : α - ω ^ log ω α < α := sub_omega0_opow_log_lt hα0
      rw [hyperlog_of_ne_zero hα0, ih _ hsub (hsub.trans hα), hyperlogPrime_comp_of_lt hlog]

/-- If $\beta \ne 0$ and $\alpha < \omega^{\log_\omega \beta}$, then
$\ell^\beta(\ell^\alpha \xi) = \ell^\beta \xi$. -/
theorem hyperlog_of_lt_omega0_opow_log {α β : Ordinal.{u}} (hβ : β ≠ 0)
    (hα : α < ω ^ log ω β) (ξ : Ordinal.{u}) :
    hyperlog β (hyperlog α ξ) = hyperlog β ξ := by
  rw [hyperlog_of_ne_zero hβ, hyperlog_of_ne_zero hβ, hyperlogPrime_hyperlog_of_lt hα]

/-- Contravariant additive index composition for hyperlogarithms: for all ordinals
$\alpha, \beta, \xi$, $\ell^{\alpha + \beta} \xi = \ell^\beta (\ell^\alpha \xi)$. -/
theorem hyperlog_add (α β ξ : Ordinal.{u}) :
    hyperlog (α + β) ξ = hyperlog β (hyperlog α ξ) := by
  induction α using WellFoundedLT.induction generalizing ξ with
  | ind α ih =>
    obtain rfl | hα := eq_or_ne α 0
    · simp
    obtain rfl | hβ := eq_or_ne β 0
    · simp
    have hαβ : α + β ≠ 0 := ((pos_iff_ne_zero.2 hα).trans_le le_self_add).ne'
    obtain hlog_eq | hlog_lt := (log_mono_right ω (le_self_add : α ≤ α + β)).eq_or_lt
    · rw [hyperlog_of_ne_zero hαβ, sub_omega0_opow_log_add_of_log_eq hα hlog_eq, ← hlog_eq,
        ih _ (sub_omega0_opow_log_lt hα), ← hyperlog_of_ne_zero hα]
    · rw [add_eq_of_log_lt hlog_lt,
        hyperlog_of_lt_omega0_opow_log hβ (lt_omega0_opow_log_of_log_lt hlog_lt)]

/-- Right-addition absorption for hyperlogarithms: if $\alpha > 0$ and $\delta > 0$, then
$\ell^\alpha(\gamma + \delta) = \ell^\alpha \delta$ for every ordinal $\gamma$. -/
theorem hyperlog_add_right {α : Ordinal.{u}} (hα : 0 < α) (γ : Ordinal.{u})
    {δ : Ordinal.{u}} (hδ : 0 < δ) :
    hyperlog α (γ + δ) = hyperlog α δ := by
  rw [hyperlog_of_ne_zero hα.ne', hyperlog_of_ne_zero hα.ne', hyperlogPrime_add_right _ _ hδ]

/-- For every fixed ordinal $\gamma$, the map $\xi \mapsto \ell^\xi \gamma$ is antitone. -/
theorem hyperlog_anti_left (γ : Ordinal.{u}) : Antitone (fun ξ : Ordinal.{u} ↦ hyperlog ξ γ) := by
  intro ξ₁ ξ₂ hle
  dsimp only
  rw [← Ordinal.add_sub_cancel_of_le hle, hyperlog_add]
  exact hyperlog_le_self _ _

/-- For all ordinals $\xi$ and $\beta$, the hyperlogarithm $\ell^\xi$ is a left inverse to the
hyperexponential $e^\xi$: $\ell^\xi (e^\xi \beta) = \beta$. -/
@[simp, grind =]
theorem hyperlog_hyperexp_self (ξ β : Ordinal.{u}) :
    hyperlog ξ (hyperexp ξ β) = β := by
  induction ξ using WellFoundedLT.induction generalizing β with
  | ind ξ ih =>
    obtain rfl | hξ := eq_or_ne ξ 0
    · simp
    · rw [hyperlog_of_ne_zero hξ, hyperexp_of_ne_zero hξ, hyperlogPrime_veblenWith_baseHyperexp,
        ih _ (sub_omega0_opow_log_lt hξ)]

/-- If $\xi \le \zeta$, then $\ell^\xi (e^\zeta \beta) = e^{-\xi + \zeta} \beta =
e^{\zeta - \xi} \beta$ for every ordinal $\beta$. -/
theorem hyperlog_hyperexp_eq_hyperexp_sub {ξ ζ : Ordinal.{u}} (h : ξ ≤ ζ) (β : Ordinal.{u}) :
    hyperlog ξ (hyperexp ζ β) = hyperexp (ζ - ξ) β := by
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le h, hyperexp_add, hyperlog_hyperexp_self]

/-- If $\xi < \zeta$, then $\ell^\xi (e^\zeta \beta) = e^{-\xi + \zeta} \beta =
e^{\zeta - \xi} \beta$ for every ordinal $\beta$. -/
theorem hyperlog_hyperexp_of_lt {ξ ζ : Ordinal.{u}} (h : ξ < ζ) (β : Ordinal.{u}) :
    hyperlog ξ (hyperexp ζ β) = hyperexp (ζ - ξ) β :=
  hyperlog_hyperexp_eq_hyperexp_sub h.le β

/-- If $\xi \le \zeta$, then $\ell^\zeta (e^\xi \beta) = \ell^{-\xi + \zeta} \beta =
\ell^{\zeta - \xi} \beta$ for every ordinal $\beta$. -/
theorem hyperlog_hyperexp_of_le {ξ ζ : Ordinal.{u}} (h : ξ ≤ ζ) (β : Ordinal.{u}) :
    hyperlog ζ (hyperexp ξ β) = hyperlog (ζ - ξ) β := by
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le h, hyperlog_add, hyperlog_hyperexp_self]

/-- Whenever $\alpha < e^\xi \beta$, we have $\ell^\xi \alpha < \beta$. -/
theorem hyperlog_lt_of_lt_hyperexp {ξ α β : Ordinal.{u}} (h : α < hyperexp ξ β) :
    hyperlog ξ α < β := by
  induction ξ using WellFoundedLT.induction generalizing α β with
  | ind ξ ih =>
    obtain rfl | hξ := eq_or_ne ξ 0
    · simpa using h
    · rw [hyperlog_of_ne_zero hξ]
      rw [hyperexp_of_ne_zero hξ] at h
      exact ih _ (sub_omega0_opow_log_lt hξ) (hyperlogPrime_lt_of_lt_veblenWith_baseHyperexp h)

/-- Whenever $\beta \le \ell^\xi \alpha$, we have $e^\xi \beta \le \alpha$. -/
theorem hyperexp_le_of_le_hyperlog {ξ α β : Ordinal.{u}} (h : β ≤ hyperlog ξ α) :
    hyperexp ξ β ≤ α := by
  by_contra! hlt
  exact (hyperlog_lt_of_lt_hyperexp hlt).not_ge h

/-- Whenever $\beta < \ell^\xi \alpha$, we have $e^\xi \beta < \alpha$. -/
theorem hyperexp_lt_of_lt_hyperlog {ξ α β : Ordinal.{u}} (h : β < hyperlog ξ α) :
    hyperexp ξ β < α := by
  refine (hyperexp_le_of_le_hyperlog h.le).lt_of_ne fun heq ↦ ?_
  rw [← heq, hyperlog_hyperexp_self] at h
  exact lt_irrefl β h

end Ordinal
