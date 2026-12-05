module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Multivariable Maximum Modulus Principle on Compact Product Sets

Extensions of the one-variable maximum modulus principle to compact subsets of `ℂ`, finite
products of compact subsets of `ℂ`, ternary complex products `ℂ × ℂ × ℂ`, and complex multivariate
polynomials `MvPolynomial ι ℂ`:

- One-variable frontier attainment `Complex.exists_mem_frontier_isMaxOn_norm_of_isCompact` for any
  nonempty compact set `K ⊆ ℂ` (including sets with empty interior such as circles and singletons),
  for functions continuous on `K` and complex differentiable on `interior K`.
- Coordinatewise inductive product theorem `Complex.exists_mem_frontier_isMaxOn_norm_pi` and empty-
  safe supremum identity `Complex.sSup_norm_image_pi_eq_frontier` over `Set.univ.pi K`.
- Ternary specializations `Complex.exists_mem_frontier_isMaxOn_norm_three` and
  `Complex.sSup_norm_image_prod_eq_frontier` over `A ×ˢ B ×ˢ C ⊆ ℂ × ℂ × ℂ`, and multivariate
  polynomial specializations `Complex.exists_mem_frontier_isMaxOn_norm_mvPolynomial` and
  `Complex.sSup_norm_eval_mvPolynomial_eq_frontier`.

## Main declarations

- `Complex.exists_mem_frontier_isMaxOn_norm_of_isCompact`
- `Complex.exists_mem_frontier_isMaxOn_norm_pi`
- `Complex.sSup_norm_image_pi_eq_frontier`
- `Complex.exists_mem_frontier_isMaxOn_norm_three`
- `Complex.sSup_norm_image_prod_eq_frontier`
- `Complex.exists_mem_frontier_isMaxOn_norm_mvPolynomial`
- `Complex.sSup_norm_eval_mvPolynomial_eq_frontier`
- `Complex.sSup_norm_eval_mvPolynomial_three_eq_frontier`
-/

public section

open Set Topology

namespace Complex

/-- On any nonempty compact subset `K ⊆ ℂ`, a function `f : ℂ → F` that is continuous on `K` and
complex differentiable on `interior K` attains the maximum of `‖f ·‖` over `K` at some point of
`frontier K`. -/
theorem exists_mem_frontier_isMaxOn_norm_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ContinuousOn f K) (hdiff : DifferentiableOn ℂ f (interior K)) :
    ∃ z ∈ frontier K, IsMaxOn (norm ∘ f) K z := by
  obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMaxOn hne hcont.norm
  by_cases hz₀_int : z₀ ∈ interior K
  · have hUbdd : Bornology.IsBounded (interior K) := hK.isBounded.subset interior_subset
    have hUne : (interior K).Nonempty := ⟨z₀, hz₀_int⟩
    have hcl : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
    have hdiffCl : DiffContOnCl ℂ f (interior K) := ⟨hdiff, hcont.mono hcl⟩
    obtain ⟨w, hw_fr, hw_max⟩ := exists_mem_frontier_isMaxOn_norm hUbdd hUne hdiffCl
    exact ⟨w, frontier_interior_subset hw_fr,
      fun x hx ↦ (hz₀ hx).trans (hw_max (subset_closure hz₀_int))⟩
  · exact ⟨z₀, ⟨subset_closure hz₀K, hz₀_int⟩, hz₀⟩

/-- **Product maximum modulus principle**: for a finite family of nonempty compact subsets
`K i ⊆ ℂ`, a map `g : (ι → ℂ) → F` that is continuous on `Set.univ.pi K` and complex
differentiable in each coordinate on `interior (K i)` attains its maximum norm over `Set.univ.pi K`
at a point whose every coordinate lies in `frontier (K i)`. -/
theorem exists_mem_frontier_isMaxOn_norm_pi
    {ι : Type*} [Finite ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {K : ι → Set ℂ} (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty)
    {g : (ι → ℂ) → F} (hcont : ContinuousOn g (Set.univ.pi K))
    (hdiff : ∀ (i : ι) (x : ι → ℂ), (∀ j ≠ i, x j ∈ K j) →
      DifferentiableOn ℂ (fun z ↦ g (Function.update x i z)) (interior (K i))) :
    ∃ x ∈ Set.univ.pi (fun i ↦ frontier (K i)), IsMaxOn (norm ∘ g) (Set.univ.pi K) x := by
  let := Fintype.ofFinite ι
  have hpi_comp : IsCompact (Set.univ.pi K) := isCompact_univ_pi hK
  have hpi_ne : (Set.univ.pi K).Nonempty := ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩
  obtain ⟨x₀, hx₀K, hx₀_max⟩ := hpi_comp.exists_isMaxOn hpi_ne hcont.norm
  suffices h : ∀ s : Finset ι, ∃ x ∈ Set.univ.pi K,
      (∀ i ∈ s, x i ∈ frontier (K i)) ∧ IsMaxOn (norm ∘ g) (Set.univ.pi K) x by
    obtain ⟨x, _, hx_fr, hx_max⟩ := h Finset.univ
    exact ⟨x, fun i _ ↦ hx_fr i (Finset.mem_univ i), hx_max⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨x₀, hx₀K, fun _ hi ↦ absurd hi (Finset.notMem_empty _), hx₀_max⟩
  | insert a t hat ih =>
    obtain ⟨x, hxK, hx_fr, hx_max⟩ := ih
    let upd : ℂ → (ι → ℂ) := Function.update x a
    have hupd_cont : Continuous upd := continuous_pi fun j ↦ by
      by_cases hj : j = a
      · subst hj; simp only [upd, Function.update_self]; exact continuous_id
      · simp only [upd, Function.update_of_ne hj]; exact continuous_const
    have hupd_maps : MapsTo upd (K a) (Set.univ.pi K) := fun z hz j _ ↦ by
      by_cases hj : j = a
      · subst hj; simpa [upd] using hz
      · simpa [upd, Function.update_of_ne hj] using hxK j trivial
    have hf_cont : ContinuousOn (g ∘ upd) (K a) := hcont.comp hupd_cont.continuousOn hupd_maps
    have hf_diff : DifferentiableOn ℂ (g ∘ upd) (interior (K a)) :=
      hdiff a x fun j _ ↦ hxK j trivial
    obtain ⟨z, hz_fr, hz_max⟩ :=
      exists_mem_frontier_isMaxOn_norm_of_isCompact (hK a) (hne a) hf_cont hf_diff
    have hzK : z ∈ K a := (hK a).isClosed.frontier_subset hz_fr
    refine ⟨upd z, hupd_maps hzK, fun i hi ↦ ?_, fun y hy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa [upd] using hz_fr
      · have hia : i ≠ a := fun h ↦ hat (h ▸ hit)
        simpa [upd, Function.update_of_ne hia] using hx_fr i hit
    · have hyx : ‖g y‖ ≤ ‖g x‖ := hx_max hy
      have hxz : ‖g (upd (x a))‖ ≤ ‖g (upd z)‖ := hz_max (hxK a trivial)
      have hupd_self : upd (x a) = x := Function.update_eq_self a x
      rw [hupd_self] at hxz
      exact hyx.trans hxz

/-- For any finite family of compact sets `K i ⊆ ℂ` (including when some `K i` is empty), the
supremum of `‖g x‖` over `Set.univ.pi K` equals its supremum over
`Set.univ.pi (fun i ↦ frontier (K i))`. -/
theorem sSup_norm_image_pi_eq_frontier
    {ι : Type*} [Finite ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {K : ι → Set ℂ} (hK : ∀ i, IsCompact (K i))
    {g : (ι → ℂ) → F} (hcont : ContinuousOn g (Set.univ.pi K))
    (hdiff : ∀ (i : ι) (x : ι → ℂ), (∀ j ≠ i, x j ∈ K j) →
      DifferentiableOn ℂ (fun z ↦ g (Function.update x i z)) (interior (K i))) :
    sSup ((norm ∘ g) '' Set.univ.pi K) =
      sSup ((norm ∘ g) '' Set.univ.pi (fun i ↦ frontier (K i))) := by
  by_cases hne : ∀ i, (K i).Nonempty
  · obtain ⟨x, hx_fr, hx_max⟩ := exists_mem_frontier_isMaxOn_norm_pi hK hne hcont hdiff
    have hx_K : x ∈ Set.univ.pi K := fun i _ ↦ (hK i).isClosed.frontier_subset (hx_fr i trivial)
    have hg_K : IsGreatest ((norm ∘ g) '' Set.univ.pi K) ((norm ∘ g) x) :=
      ⟨mem_image_of_mem _ hx_K, by rintro _ ⟨y, hy, rfl⟩; exact hx_max hy⟩
    have hg_fr : IsGreatest ((norm ∘ g) '' Set.univ.pi (fun i ↦ frontier (K i))) ((norm ∘ g) x) :=
      ⟨mem_image_of_mem _ hx_fr, by
        rintro _ ⟨y, hy, rfl⟩
        exact hx_max fun i _ ↦ (hK i).isClosed.frontier_subset (hy i trivial)⟩
    rw [hg_K.csSup_eq, hg_fr.csSup_eq]
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have h1 : Set.univ.pi K = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
      have hx0 := hx i₀ trivial; rw [hi₀] at hx0; exact hx0
    have h2 : Set.univ.pi (fun i ↦ frontier (K i)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have hx0 := hx i₀ trivial
        dsimp only at hx0; rw [hi₀, frontier_empty] at hx0; exact hx0
    rw [h1, h2]

private noncomputable def threeToPi (p : ℂ × ℂ × ℂ) : Fin 3 → ℂ := ![p.1, p.2.1, p.2.2]

private noncomputable def piToThree (x : Fin 3 → ℂ) : ℂ × ℂ × ℂ := (x 0, x 1, x 2)

private noncomputable def threeSet (A B C : Set ℂ) : Fin 3 → Set ℂ := ![A, B, C]

private lemma mem_univ_pi_threeSet_iff {A B C : Set ℂ} {x : Fin 3 → ℂ} :
    x ∈ Set.univ.pi (threeSet A B C) ↔ piToThree x ∈ A ×ˢ B ×ˢ C := by
  constructor
  · intro h
    exact ⟨h 0 trivial, h 1 trivial, h 2 trivial⟩
  · rintro ⟨h0, h1, h2⟩ i _
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private lemma threeToPi_piToThree (x : Fin 3 → ℂ) : threeToPi (piToThree x) = x := by
  funext i; fin_cases i <;> rfl

private lemma piToThree_threeToPi (p : ℂ × ℂ × ℂ) : piToThree (threeToPi p) = p := rfl

private lemma continuous_piToThree : Continuous piToThree :=
  (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))

private lemma continuous_threeToPi : Continuous threeToPi :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

/-- Ternary product maximum modulus principle on `A ×ˢ B ×ˢ C ⊆ ℂ × ℂ × ℂ` for nonempty compact
subsets `A`, `B`, `C`. -/
theorem exists_mem_frontier_isMaxOn_norm_three
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B C : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty)
    {f : ℂ → ℂ → ℂ → F}
    (hcont : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) (A ×ˢ B ×ˢ C))
    (hd₁ : ∀ b ∈ B, ∀ c ∈ C, DifferentiableOn ℂ (fun a ↦ f a b c) (interior A))
    (hd₂ : ∀ a ∈ A, ∀ c ∈ C, DifferentiableOn ℂ (fun b ↦ f a b c) (interior B))
    (hd₃ : ∀ a ∈ A, ∀ b ∈ B, DifferentiableOn ℂ (fun c ↦ f a b c) (interior C)) :
    ∃ a ∈ frontier A, ∃ b ∈ frontier B, ∃ c ∈ frontier C,
      IsMaxOn (fun p : ℂ × ℂ × ℂ ↦ ‖f p.1 p.2.1 p.2.2‖) (A ×ˢ B ×ˢ C) (a, b, c) := by
  let g : (Fin 3 → ℂ) → F := fun x ↦ f (x 0) (x 1) (x 2)
  have hK : ∀ i : Fin 3, IsCompact (threeSet A B C i) := fun i ↦ by
    fin_cases i <;> simp [threeSet, hA, hB, hC]
  have hne : ∀ i : Fin 3, (threeSet A B C i).Nonempty := fun i ↦ by
    fin_cases i <;> simp [threeSet, hAne, hBne, hCne]
  have hg_cont : ContinuousOn g (Set.univ.pi (threeSet A B C)) :=
    hcont.comp continuous_piToThree.continuousOn fun _ hx ↦ mem_univ_pi_threeSet_iff.mp hx
  have hg_diff : ∀ (i : Fin 3) (x : Fin 3 → ℂ), (∀ j ≠ i, x j ∈ threeSet A B C j) →
      DifferentiableOn ℂ (fun z ↦ g (Function.update x i z)) (interior (threeSet A B C i)) := by
    intro i x hx
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hfn : (fun z ↦ g (Function.update x 0 z)) = fun z ↦ f z (x 1) (x 2) := by
        funext z; simp [g]
      rw [hfn]
      exact hd₁ (x 1) (hx 1 (by decide)) (x 2) (hx 2 (by decide))
    · have hfn : (fun z ↦ g (Function.update x 1 z)) = fun z ↦ f (x 0) z (x 2) := by
        funext z; simp [g]
      rw [hfn]
      exact hd₂ (x 0) (hx 0 (by decide)) (x 2) (hx 2 (by decide))
    · have hfn : (fun z ↦ g (Function.update x 2 z)) = fun z ↦ f (x 0) (x 1) z := by
        funext z; simp [g]
      rw [hfn]
      exact hd₃ (x 0) (hx 0 (by decide)) (x 1) (hx 1 (by decide))
  obtain ⟨x, hx_fr, hx_max⟩ := exists_mem_frontier_isMaxOn_norm_pi hK hne hg_cont hg_diff
  refine ⟨x 0, hx_fr 0 trivial, x 1, hx_fr 1 trivial, x 2, hx_fr 2 trivial, fun p hp ↦ ?_⟩
  have hpi : threeToPi p ∈ Set.univ.pi (threeSet A B C) :=
    mem_univ_pi_threeSet_iff.mpr (by simpa [piToThree_threeToPi] using hp)
  simpa [g, threeToPi] using hx_max hpi

/-- Ternary product supremum identity: for compact sets `A, B, C ⊆ ℂ` and `f : ℂ → ℂ → ℂ → F`
continuous on `A ×ˢ B ×ˢ C` and separately holomorphic on each interior, the supremum of `‖f‖`
over `A ×ˢ B ×ˢ C` equals its supremum over `frontier A ×ˢ frontier B ×ˢ frontier C`. -/
theorem sSup_norm_image_prod_eq_frontier
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B C : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    {f : ℂ → ℂ → ℂ → F}
    (hcont : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) (A ×ˢ B ×ˢ C))
    (hd₁ : ∀ b ∈ B, ∀ c ∈ C, DifferentiableOn ℂ (fun a ↦ f a b c) (interior A))
    (hd₂ : ∀ a ∈ A, ∀ c ∈ C, DifferentiableOn ℂ (fun b ↦ f a b c) (interior B))
    (hd₃ : ∀ a ∈ A, ∀ b ∈ B, DifferentiableOn ℂ (fun c ↦ f a b c) (interior C)) :
    sSup ((fun p : ℂ × ℂ × ℂ ↦ ‖f p.1 p.2.1 p.2.2‖) '' (A ×ˢ B ×ˢ C)) =
      sSup ((fun p : ℂ × ℂ × ℂ ↦ ‖f p.1 p.2.1 p.2.2‖) ''
        (frontier A ×ˢ frontier B ×ˢ frontier C)) := by
  let g : (Fin 3 → ℂ) → F := fun x ↦ f (x 0) (x 1) (x 2)
  have hK : ∀ i : Fin 3, IsCompact (threeSet A B C i) := fun i ↦ by
    fin_cases i <;> simp [threeSet, hA, hB, hC]
  have hg_cont : ContinuousOn g (Set.univ.pi (threeSet A B C)) :=
    hcont.comp continuous_piToThree.continuousOn fun _ hx ↦ mem_univ_pi_threeSet_iff.mp hx
  have hg_diff : ∀ (i : Fin 3) (x : Fin 3 → ℂ), (∀ j ≠ i, x j ∈ threeSet A B C j) →
      DifferentiableOn ℂ (fun z ↦ g (Function.update x i z)) (interior (threeSet A B C i)) := by
    intro i x hx
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hfn : (fun z ↦ g (Function.update x 0 z)) = fun z ↦ f z (x 1) (x 2) := by
        funext z; simp [g]
      rw [hfn]
      exact hd₁ (x 1) (hx 1 (by decide)) (x 2) (hx 2 (by decide))
    · have hfn : (fun z ↦ g (Function.update x 1 z)) = fun z ↦ f (x 0) z (x 2) := by
        funext z; simp [g]
      rw [hfn]
      exact hd₂ (x 0) (hx 0 (by decide)) (x 2) (hx 2 (by decide))
    · have hfn : (fun z ↦ g (Function.update x 2 z)) = fun z ↦ f (x 0) (x 1) z := by
        funext z; simp [g]
      rw [hfn]
      exact hd₃ (x 0) (hx 0 (by decide)) (x 1) (hx 1 (by decide))
  have hpi := sSup_norm_image_pi_eq_frontier hK hg_cont hg_diff
  have himg1 : (fun p : ℂ × ℂ × ℂ ↦ ‖f p.1 p.2.1 p.2.2‖) '' (A ×ˢ B ×ˢ C) =
      (norm ∘ g) '' Set.univ.pi (threeSet A B C) := by
    ext r; simp only [Set.mem_image, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨threeToPi p, mem_univ_pi_threeSet_iff.mpr hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨piToThree x, mem_univ_pi_threeSet_iff.mp hx, rfl⟩
  have himg2 : (fun p : ℂ × ℂ × ℂ ↦ ‖f p.1 p.2.1 p.2.2‖) ''
        (frontier A ×ˢ frontier B ×ˢ frontier C) =
      (norm ∘ g) '' Set.univ.pi (fun i ↦ frontier (threeSet A B C i)) := by
    ext r; simp only [Set.mem_image, Function.comp_apply]
    have hfr_set : (fun i : Fin 3 ↦ frontier (threeSet A B C i)) =
        threeSet (frontier A) (frontier B) (frontier C) := by
      funext i; fin_cases i <;> rfl
    rw [hfr_set]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨threeToPi p, mem_univ_pi_threeSet_iff.mpr hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨piToThree x, mem_univ_pi_threeSet_iff.mp hx, rfl⟩
  rw [himg1, himg2, hpi]

private lemma continuous_mvPolynomial_eval {ι : Type*} (p : MvPolynomial ι ℂ) :
    Continuous (fun x : ι → ℂ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X q k hq =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hq.mul (continuous_apply k)

private lemma differentiable_mvPolynomial_eval_update {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) :
    Differentiable ℂ (fun z : ℂ ↦ MvPolynomial.eval (Function.update x i z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact differentiable_const a
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X q k hq =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    refine hq.mul ?_
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]

/-- **Multivariate polynomial maximum modulus principle**: for a finite family of nonempty compact
subsets `K i ⊆ ℂ` and any polynomial `p : MvPolynomial ι ℂ`, `‖MvPolynomial.eval · p‖` attains its
maximum over `Set.univ.pi K` at a point whose every coordinate lies in `frontier (K i)`. -/
theorem exists_mem_frontier_isMaxOn_norm_mvPolynomial
    {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty) (p : MvPolynomial ι ℂ) :
    ∃ x ∈ Set.univ.pi (fun i ↦ frontier (K i)),
      IsMaxOn (fun y ↦ ‖MvPolynomial.eval y p‖) (Set.univ.pi K) x := by
  classical
  exact exists_mem_frontier_isMaxOn_norm_pi hK hne (continuous_mvPolynomial_eval p).continuousOn
    fun i x _ ↦ (differentiable_mvPolynomial_eval_update p x i).differentiableOn

/-- For a finite family of compact subsets `K i ⊆ ℂ` and any polynomial `p : MvPolynomial ι ℂ`, the
supremum of `‖MvPolynomial.eval x p‖` over `Set.univ.pi K` equals its supremum over
`Set.univ.pi (fun i ↦ frontier (K i))`. -/
theorem sSup_norm_eval_mvPolynomial_eq_frontier
    {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (p : MvPolynomial ι ℂ) :
    sSup ((fun x ↦ ‖MvPolynomial.eval x p‖) '' Set.univ.pi K) =
      sSup ((fun x ↦ ‖MvPolynomial.eval x p‖) '' Set.univ.pi (fun i ↦ frontier (K i))) := by
  classical
  exact sSup_norm_image_pi_eq_frontier hK (continuous_mvPolynomial_eval p).continuousOn
    fun i x _ ↦ (differentiable_mvPolynomial_eval_update p x i).differentiableOn

/-- Ternary multivariate polynomial maximum modulus identity: for compact subsets `A, B, C ⊆ ℂ`
and any polynomial `p : MvPolynomial (Fin 3) ℂ`, the supremum of `‖MvPolynomial.eval ![a, b, c] p‖`
over `A ×ˢ B ×ˢ C` equals its supremum over `frontier A ×ˢ frontier B ×ˢ frontier C`. -/
theorem sSup_norm_eval_mvPolynomial_three_eq_frontier
    {A B C : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (p : MvPolynomial (Fin 3) ℂ) :
    sSup ((fun q : ℂ × ℂ × ℂ ↦ ‖MvPolynomial.eval ![q.1, q.2.1, q.2.2] p‖) '' (A ×ˢ B ×ˢ C)) =
      sSup ((fun q : ℂ × ℂ × ℂ ↦ ‖MvPolynomial.eval ![q.1, q.2.1, q.2.2] p‖) ''
        (frontier A ×ˢ frontier B ×ˢ frontier C)) := by
  have hcont : Continuous (fun q : ℂ × ℂ × ℂ ↦ MvPolynomial.eval ![q.1, q.2.1, q.2.2] p) :=
    (continuous_mvPolynomial_eval p).comp continuous_threeToPi
  refine sSup_norm_image_prod_eq_frontier (f := fun a b c ↦ MvPolynomial.eval ![a, b, c] p)
    hA hB hC (hcont.continuousOn (s := A ×ˢ B ×ˢ C)) ?_ ?_ ?_
  · intro b _ c _
    have heq : (fun a ↦ MvPolynomial.eval ![a, b, c] p) =
        fun a ↦ MvPolynomial.eval (Function.update ![0, b, c] 0 a) p := by
      funext a
      have hvec : ![a, b, c] = Function.update ![0, b, c] 0 a := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
    rw [heq]; exact (differentiable_mvPolynomial_eval_update p ![0, b, c] 0).differentiableOn
  · intro a _ c _
    have heq : (fun b ↦ MvPolynomial.eval ![a, b, c] p) =
        fun b ↦ MvPolynomial.eval (Function.update ![a, 0, c] 1 b) p := by
      funext b
      have hvec : ![a, b, c] = Function.update ![a, 0, c] 1 b := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
    rw [heq]; exact (differentiable_mvPolynomial_eval_update p ![a, 0, c] 1).differentiableOn
  · intro a _ b _
    have heq : (fun c ↦ MvPolynomial.eval ![a, b, c] p) =
        fun c ↦ MvPolynomial.eval (Function.update ![a, b, 0] 2 c) p := by
      funext c
      have hvec : ![a, b, c] = Function.update ![a, b, 0] 2 c := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
    rw [heq]; exact (differentiable_mvPolynomial_eval_update p ![a, b, 0] 2).differentiableOn

end Complex
