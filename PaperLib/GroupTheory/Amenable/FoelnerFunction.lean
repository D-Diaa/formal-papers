/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Amenable.ControlledFoelner

/-!
# The Følner Function, Generator Invariance, and Superexponential Obstructions

Generator-change invariance for right Følner boundaries, Cayley word diameters, and controlled
Følner sequences, together with the group Følner function `PaperLib.Group.foelnerFunction`, the
exponential subsequence upper bound along controlled Følner sequences, and the obstruction for
groups with superexponential Følner function
(`PaperLib.Group.HasSuperexponentialFoelnerFunction`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Group.foelnerFunction`: the right-boundary Følner function $\mathrm{Føl}_{G, S}(k)$
  measuring the minimum cardinality of a nonempty finite subset `F ⊆ G` with
  `k · |∂_S^R F| ≤ |F|`.
* `PaperLib.Group.HasSuperexponentialFoelnerFunction`: superexponential growth of
  `PaperLib.Group.foelnerFunction S k` as `k → ∞`.

## Main results

* `PaperLib.Group.IsFiniteSymmGenSet.isSymmetricGeneratingSet`,
  `PaperLib.Group.IsSymmetricGeneratingSet.exists_ncard_folnerRightBoundary_le`,
  `PaperLib.Group.IsSymmetricGeneratingSet.exists_cayleyWordLength_le`,
  `PaperLib.Group.IsSymmetricGeneratingSet.exists_wordDiam_le`,
  `PaperLib.Group.IsControlledRightFoelnerSeq.of_isSymmetricGeneratingSet`,
  `PaperLib.Group.HasControlledFoelnerSeq.exists_isControlledRightFoelnerSeq`: generator-change
  invariance across arbitrary finite symmetric generating sets.
* `PaperLib.Group.foelnerFunction_zero`, `PaperLib.Group.foelnerFunction_insert_one`,
  `PaperLib.Group.foelnerFunction_le_card`, `PaperLib.Group.one_le_foelnerFunction_of_exists`,
  `PaperLib.Group.exists_card_eq_foelnerFunction_of_exists`,
  `PaperLib.Group.foelnerFunction_mono_of_exists`,
  `PaperLib.Group.le_foelnerFunction_of_infinite`,
  `PaperLib.Group.foelnerFunction_le_card_of_finite`,
  `PaperLib.Group.exists_foelner_witness_of_hasFoelnerSets`,
  `PaperLib.Group.le_foelnerFunction_of_hasFoelnerSets_of_infinite`: elementary bounds, attainment,
  monotonicity, linear lower bounds on infinite groups, and finite-group saturation.
* `PaperLib.Group.IsControlledRightFoelnerSeq.exists_foelnerFunction_subseq_le_exp`,
  `PaperLib.Group.HasSuperexponentialFoelnerFunction.eventually_exp_lt`,
  `PaperLib.Group.not_hasSuperexponentialFoelnerFunction_of_finite`,
  `PaperLib.Group.HasSuperexponentialFoelnerFunction.not_hasControlledFoelnerSeq`,
  `PaperLib.Group.HasSuperexponentialFoelnerFunction.of_isSymmetricGeneratingSet`: subsequence
  exponential bound along controlled Følner sequences, generator invariance, and non-existence of
  controlled Følner sequences under superexponential Følner growth.
* `PaperLib.Group.foelnerFunction_intSymmGenSet_le`,
  `PaperLib.Group.not_hasSuperexponentialFoelnerFunction_intSymmGenSet`: linear-growth witness on
  `Multiplicative ℤ`.

## References

* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer-Verlag, Berlin, 2010, doi:10.1007/978-3-642-14034-1.
* Y. Cornulier and R. Tessera, *On the vanishing of reduced 1-cohomology for Banach
  representations*, Ann. Inst. Fourier 70 (2020), 1951–2003.
* A. Erschler, *On isoperimetric profiles of finitely generated groups*, Geom. Dedicata 100
  (2003), 157–171, doi:10.1023/a:1025849602376.
* M. Gromov, *Asymptotic invariants of infinite groups*, in *Geometric Group Theory*, vol. 2,
  London Math. Soc. Lecture Note Ser. 182, Cambridge Univ. Press, 1993.
* A. L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American
  Mathematical Society, 1988, doi:10.1090/surv/029.
* R. Tessera, *Vanishing of the first reduced cohomology with values in an $L^p$-representation*,
  Ann. Inst. Fourier 59 (2009), 851–876, doi:10.5802/aif.2449.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics,
  vol. 138, Cambridge University Press, 2000, doi:10.1017/cbo9780511470967.

## Tags

Følner function, controlled Følner sequence, isoperimetric profile, amenable group
-/

public section

open Filter Set Group
open scoped Pointwise symmDiff

namespace PaperLib.Group

private lemma ncard_folnerRightBoundary_le_sum_filter {G : Type*} [_root_.Group G]
    [DecidableEq G] {S : Set G} (hSfin : S.Finite) (F : Finset G) :
    (folnerRightBoundary S F).ncard ≤
      ∑ s ∈ hSfin.toFinset, (F.filter fun x ↦ x * s ∉ F).card := by
  have hsub : folnerRightBoundaryFinset S F ⊆
      hSfin.toFinset.biUnion fun s ↦ F.filter fun x ↦ x * s ∉ F := by
    intro x hx
    obtain ⟨hxF, s, hs, hxs⟩ := mem_folnerRightBoundaryFinset_iff.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨s, hSfin.mem_toFinset.mpr hs, Finset.mem_filter.mpr ⟨hxF, hxs⟩⟩
  rw [← card_folnerRightBoundaryFinset]
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

section GeneratorInvariance

variable {G : Type*} [_root_.Group G]

/-- Every `Group.IsFiniteSymmGenSet` satisfies `Group.IsSymmetricGeneratingSet`. -/
theorem IsFiniteSymmGenSet.isSymmetricGeneratingSet {S : Set G} (hS : IsFiniteSymmGenSet S) :
    IsSymmetricGeneratingSet S :=
  ⟨hS.inv_eq_self, hS.closure_eq_top⟩

/-- Comparison of right Følner boundaries: for any finite subset `S₁` and any finite symmetric
generating set `S₂`, there exists `K ≥ 1` such that `|∂_{S₁}^R F| ≤ K · |∂_{S₂}^R F|` for every
`F : Finset G`. -/
theorem IsSymmetricGeneratingSet.exists_ncard_folnerRightBoundary_le {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₂fin : S₂.Finite) (hS₂ : IsSymmetricGeneratingSet S₂) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ F : Finset G,
      (folnerRightBoundary S₁ F).ncard ≤ K * (folnerRightBoundary S₂ F).ncard := by
  classical
  let S₂' : Set G := insert (1 : G) S₂
  have hS₂' : IsFiniteSymmGenSet S₂' := isFiniteSymmGenSet_insert_one hS₂fin hS₂
  let S₁fin : Finset G := hS₁fin.toFinset
  let K : ℕ := max 1 (∑ s ∈ S₁fin, 2 * cayleyWordLength S₂' s)
  refine ⟨K, le_max_left 1 _, fun F ↦ ?_⟩
  have hstep : ∀ s ∈ S₁fin, (F.filter fun x ↦ x * s ∉ F).card ≤
      2 * cayleyWordLength S₂' s * (folnerRightBoundary S₂ F).ncard := fun s _ ↦ by
    have hinj : (F.filter fun x ↦ x * s ∉ F).card ≤ ((F * {s}) ∆ F).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ x * s) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ mul_right_cancel h)
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_symmDiff]
      exact Or.inl ⟨Finset.mem_mul.mpr ⟨x, hx.1, s, Finset.mem_singleton_self s, rfl⟩, hx.2⟩
    have hbd := card_mul_singleton_symmDiff_le_mul_wordLength hS₂' F s
    rw [folnerRightBoundary_insert_one] at hbd
    exact hinj.trans hbd
  have hsum_le : (folnerRightBoundary S₁ F).ncard ≤
      ∑ s ∈ S₁fin, 2 * cayleyWordLength S₂' s * (folnerRightBoundary S₂ F).ncard :=
    (ncard_folnerRightBoundary_le_sum_filter hS₁fin F).trans (Finset.sum_le_sum hstep)
  calc (folnerRightBoundary S₁ F).ncard
      ≤ (∑ s ∈ S₁fin, 2 * cayleyWordLength S₂' s) * (folnerRightBoundary S₂ F).ncard := by
          simpa only [Finset.sum_mul] using hsum_le
    _ ≤ K * (folnerRightBoundary S₂ F).ncard := Nat.mul_le_mul_right _ (le_max_right 1 _)

/-- Bi-Lipschitz word-length comparison across any two finite symmetric generating sets (without
requiring `1 ∈ S₁` or `1 ∈ S₂`). -/
theorem IsSymmetricGeneratingSet.exists_cayleyWordLength_le {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₁ : IsSymmetricGeneratingSet S₁) (hS₂fin : S₂.Finite)
    (hS₂ : IsSymmetricGeneratingSet S₂) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ g : G, cayleyWordLength S₁ g ≤ L * cayleyWordLength S₂ g := by
  have hS₁' := isFiniteSymmGenSet_insert_one hS₁fin hS₁
  have hS₂' := isFiniteSymmGenSet_insert_one hS₂fin hS₂
  obtain ⟨L, hL, hball⟩ := exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet hS₁' hS₂'
  refine ⟨L, hL, fun g ↦ ?_⟩
  rw [← cayleyWordLength_insert_one S₁ g, ← cayleyWordLength_insert_one S₂ g]
  exact cayleyWordLength_le_of_mem
    ((hball (cayleyWordLength (insert 1 S₂) g)).2 (hS₂'.mem_cayleyBall_cayleyWordLength g))

/-- Comparison of left-invariant Cayley word diameters across any two finite symmetric generating
sets `S₁` and `S₂`: there exists `L ≥ 1` such that `diam_{S₁}(F) ≤ L · diam_{S₂}(F)` for every
`F : Finset G`. -/
theorem IsSymmetricGeneratingSet.exists_wordDiam_le {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₁ : IsSymmetricGeneratingSet S₁) (hS₂fin : S₂.Finite)
    (hS₂ : IsSymmetricGeneratingSet S₂) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ F : Finset G, wordDiam S₁ F ≤ L * wordDiam S₂ F := by
  obtain ⟨L, hL, hlen⟩ :=
    IsSymmetricGeneratingSet.exists_cayleyWordLength_le hS₁fin hS₁ hS₂fin hS₂
  refine ⟨L, hL, fun F ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · refine (wordDiam_le_iff hF).mpr fun x hx y hy ↦ ?_
    calc cayleyWordDist S₁ x y
        = cayleyWordLength S₁ (x⁻¹ * y) := cayleyWordDist_def S₁ x y
      _ ≤ L * cayleyWordLength S₂ (x⁻¹ * y) := hlen (x⁻¹ * y)
      _ = L * cayleyWordDist S₂ x y := by rw [cayleyWordDist_def]
      _ ≤ L * wordDiam S₂ F := Nat.mul_le_mul_left L (le_wordDiam_of_mem hx hy)

/-- Generator invariance of controlled right Følner sequences: a sequence controlled with respect
to one finite symmetric generating set `S₁` is controlled with respect to every finite symmetric
generating set `S₂`. -/
theorem IsControlledRightFoelnerSeq.of_isSymmetricGeneratingSet {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₁ : IsSymmetricGeneratingSet S₁) (hS₂fin : S₂.Finite)
    (hS₂ : IsSymmetricGeneratingSet S₂) {F : ℕ → Finset G}
    (hF : IsControlledRightFoelnerSeq S₁ F) :
    IsControlledRightFoelnerSeq S₂ F := by
  obtain ⟨K, _, hbd⟩ :=
    IsSymmetricGeneratingSet.exists_ncard_folnerRightBoundary_le hS₂fin hS₁fin hS₁
  obtain ⟨L, _, hdiam₁⟩ := IsSymmetricGeneratingSet.exists_wordDiam_le hS₁fin hS₁ hS₂fin hS₂
  obtain ⟨M, _, hdiam₂⟩ := IsSymmetricGeneratingSet.exists_wordDiam_le hS₂fin hS₂ hS₁fin hS₁
  obtain ⟨C, hCpos, hC⟩ := (isControlledRightFoelnerSeq_iff.mp hF).2
  rw [isControlledRightFoelnerSeq_iff, isRightBoundaryFoelnerSeq_iff]
  refine ⟨⟨hF.nonempty, ?_⟩, (K : ℝ) * (M : ℝ) * C, by positivity, fun n ↦ ⟨?_, ?_⟩⟩
  · refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) (by simpa using hF.isRightBoundaryFoelnerSeq.tendsto.const_mul (K : ℝ))
    have hbdR : ((folnerRightBoundary S₂ (F n)).ncard : ℝ) ≤
        (K : ℝ) * (folnerRightBoundary S₁ (F n)).ncard := by
      exact_mod_cast hbd (F n)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbdR (Nat.cast_nonneg _)
  · intro hdiam0
    have h₁0 : wordDiam S₁ (F n) = 0 :=
      Nat.eq_zero_of_le_zero ((hdiam₁ (F n)).trans_eq (by rw [hdiam0, Nat.mul_zero]))
    have hbd1 : (folnerRightBoundary S₁ (F n)).ncard = 0 := (hC n).1 h₁0
    exact Nat.eq_zero_of_le_zero ((hbd (F n)).trans_eq (by rw [hbd1, Nat.mul_zero]))
  · have hbdR : ((folnerRightBoundary S₂ (F n)).ncard : ℝ) ≤
        (K : ℝ) * (folnerRightBoundary S₁ (F n)).ncard := by
      exact_mod_cast hbd (F n)
    have hdiamR : (wordDiam S₂ (F n) : ℝ) ≤ (M : ℝ) * (wordDiam S₁ (F n) : ℝ) := by
      exact_mod_cast hdiam₂ (F n)
    calc ((folnerRightBoundary S₂ (F n)).ncard : ℝ) * (wordDiam S₂ (F n) : ℝ)
        ≤ ((K : ℝ) * (folnerRightBoundary S₁ (F n)).ncard) *
            ((M : ℝ) * (wordDiam S₁ (F n) : ℝ)) :=
          mul_le_mul hbdR hdiamR (Nat.cast_nonneg _) (by positivity)
      _ = (K : ℝ) * (M : ℝ) *
            (((folnerRightBoundary S₁ (F n)).ncard : ℝ) * (wordDiam S₁ (F n) : ℝ)) := by
          ring
      _ ≤ (K : ℝ) * (M : ℝ) * (C * (F n).card) :=
          mul_le_mul_of_nonneg_left (hC n).2 (by positivity)
      _ = (K : ℝ) * (M : ℝ) * C * (F n).card := by ring

/-- If `G` admits a controlled Følner sequence, then every finite symmetric generating set `S` of
`G` admits a controlled right `S`-Følner sequence. -/
theorem HasControlledFoelnerSeq.exists_isControlledRightFoelnerSeq
    (h : HasControlledFoelnerSeq G) {S : Set G} (hfin : S.Finite)
    (hS : IsSymmetricGeneratingSet S) :
    ∃ F : ℕ → Finset G, IsControlledRightFoelnerSeq S F := by
  obtain ⟨S₀, hS₀fin, hS₀, F, hF⟩ := (hasControlledFoelnerSeq_iff_isSymmetricGeneratingSet G).mp h
  exact ⟨F, IsControlledRightFoelnerSeq.of_isSymmetricGeneratingSet hS₀fin hS₀ hfin hS hF⟩

end GeneratorInvariance

section FoelnerFunction

variable {G : Type*} [_root_.Group G]

/-- The **Følner function** $\mathrm{Føl}_{G, S}(k)$ (Gromov–Vershik–Erschler) of `G` with
respect to `S : Set G`: the least cardinality `|F|` of a nonempty finite subset `F ⊆ G` satisfying
`k · |∂_S^R F| ≤ |F|`, and `0` if no such subset exists. -/
noncomputable def foelnerFunction (S : Set G) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset G, F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card ∧
    F.card = m}

/-- Unfolding identity for `PaperLib.Group.foelnerFunction`. -/
theorem foelnerFunction_def (S : Set G) (k : ℕ) :
    foelnerFunction S k =
      sInf {m : ℕ | ∃ F : Finset G, F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card ∧
        F.card = m} := by
  rfl

/-- Every `S : Set G` satisfies `PaperLib.Group.foelnerFunction S 0 = 1`. -/
@[simp] theorem foelnerFunction_zero (S : Set G) : foelnerFunction S 0 = 1 := by
  rw [foelnerFunction_def]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨{1}, Finset.singleton_nonempty 1, by simp, Finset.card_singleton 1⟩
  · refine le_csInf ⟨1, {1}, Finset.singleton_nonempty 1, by simp, Finset.card_singleton 1⟩ ?_
    rintro _ ⟨F, hF, _, rfl⟩
    exact hF.card_pos

/-- Adjoining the identity element `1` to `S` does not change `PaperLib.Group.foelnerFunction`. -/
@[simp] theorem foelnerFunction_insert_one (S : Set G) (k : ℕ) :
    foelnerFunction (insert (1 : G) S) k = foelnerFunction S k := by
  simp only [foelnerFunction_def, folnerRightBoundary_insert_one]

/-- Witness upper bound for `PaperLib.Group.foelnerFunction`: if `F` is nonempty and
`k · |∂_S^R F| ≤ |F|`, then `foelnerFunction S k ≤ |F|`. -/
theorem foelnerFunction_le_card {S : Set G} {k : ℕ} {F : Finset G} (hF : F.Nonempty)
    (hbd : k * (folnerRightBoundary S F).ncard ≤ F.card) :
    foelnerFunction S k ≤ F.card :=
  Nat.sInf_le ⟨F, hF, hbd, rfl⟩

/-- Positivity of `PaperLib.Group.foelnerFunction`: whenever some nonempty finite witness satisfies
`k · |∂_S^R F| ≤ |F|`, `1 ≤ foelnerFunction S k`. -/
theorem one_le_foelnerFunction_of_exists {S : Set G} {k : ℕ}
    (hex : ∃ F : Finset G, F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card) :
    1 ≤ foelnerFunction S k := by
  obtain ⟨F, hF, hbd⟩ := hex
  rw [foelnerFunction_def]
  refine le_csInf ⟨F.card, F, hF, hbd, rfl⟩ ?_
  rintro _ ⟨F', hF', _, rfl⟩
  exact hF'.card_pos

/-- Attainment of the infimum in `PaperLib.Group.foelnerFunction`: whenever a `k`-Følner witness
exists, some nonempty finite set `F` realizes `F.card = foelnerFunction S k` and
`k · |∂_S^R F| ≤ F.card`. -/
theorem exists_card_eq_foelnerFunction_of_exists {S : Set G} {k : ℕ}
    (hex : ∃ F : Finset G, F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card) :
    ∃ F : Finset G,
      F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card ∧
        F.card = foelnerFunction S k := by
  obtain ⟨F₀, hF₀, hbd₀⟩ := hex
  rw [foelnerFunction_def]
  exact Nat.sInf_mem (s := {m : ℕ | ∃ F : Finset G,
    F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card ∧ F.card = m})
    ⟨F₀.card, F₀, hF₀, hbd₀, rfl⟩

/-- Monotonicity of `PaperLib.Group.foelnerFunction` in `k` whenever a witness exists at the
larger threshold `k₂`. -/
theorem foelnerFunction_mono_of_exists {S : Set G} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hex : ∃ F : Finset G, F.Nonempty ∧ k₂ * (folnerRightBoundary S F).ncard ≤ F.card) :
    foelnerFunction S k₁ ≤ foelnerFunction S k₂ := by
  obtain ⟨F, hF, hbd, hcard⟩ := exists_card_eq_foelnerFunction_of_exists hex
  rw [← hcard]
  exact foelnerFunction_le_card hF ((Nat.mul_le_mul_right _ hk).trans hbd)

/-- Linear lower bound `k ≤ PaperLib.Group.foelnerFunction S k` on infinite groups for any finite
symmetric generating set `S` admitting a `k`-Følner witness. -/
theorem le_foelnerFunction_of_infinite [Infinite G] {S : Set G} (hfin : S.Finite)
    (hS : IsSymmetricGeneratingSet S) {k : ℕ}
    (hex : ∃ F : Finset G, F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card) :
    k ≤ foelnerFunction S k := by
  obtain ⟨F, hF, hbd⟩ := hex
  rw [foelnerFunction_def]
  refine le_csInf ⟨F.card, F, hF, hbd, rfl⟩ ?_
  rintro _ ⟨F', hF', hbd', rfl⟩
  have hS' : IsFiniteSymmGenSet (insert (1 : G) S) := isFiniteSymmGenSet_insert_one hfin hS
  have hne : (folnerRightBoundary S F').Nonempty := by
    rw [← folnerRightBoundary_insert_one]
    exact folnerRightBoundary_nonempty_of_infinite hS' hF'
  have hpos : 1 ≤ (folnerRightBoundary S F').ncard :=
    (Set.ncard_pos (finite_folnerRightBoundary S F')).mpr hne
  exact (Nat.le_mul_of_pos_right k hpos).trans hbd'

/-- On any finite group `G`, `PaperLib.Group.foelnerFunction S k ≤ Nat.card G` for every `S` and
`k`. -/
theorem foelnerFunction_le_card_of_finite [Finite G] (S : Set G) (k : ℕ) :
    foelnerFunction S k ≤ Nat.card G := by
  let _inst : Fintype G := Fintype.ofFinite G
  have hbd : (folnerRightBoundary S Finset.univ).ncard = 0 := by
    rw [Set.ncard_eq_zero (finite_folnerRightBoundary S Finset.univ),
      Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨_, s, _, hxs⟩ := mem_folnerRightBoundary_iff.mp hx
    exact hxs (Finset.mem_univ _)
  calc foelnerFunction S k
      ≤ (Finset.univ : Finset G).card :=
        foelnerFunction_le_card Finset.univ_nonempty
          (by rw [hbd, Nat.mul_zero]; exact Nat.zero_le _)
    _ = Nat.card G := (Nat.card_eq_fintype_card).symm

/-- Every group with counting-measure Følner sets (`TauCeti.HasFoelnerSets G`) admits a finite
nonempty right-boundary `k`-Følner witness for every finite subset `S ⊆ G` and every `k : ℕ`. -/
theorem exists_foelner_witness_of_hasFoelnerSets {S : Set G} (hfin : S.Finite)
    (hG : TauCeti.HasFoelnerSets G) (k : ℕ) :
    ∃ F : Finset G, F.Nonempty ∧ k * (folnerRightBoundary S F).ncard ≤ F.card := by
  classical
  let Sfin : Finset G := hfin.toFinset
  let K : Finset G := Sfin.image (·⁻¹)
  let ε : ℝ := 1 / ((k : ℝ) * (Sfin.card : ℝ) + 1)
  obtain ⟨E, hE, hEbd⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) K ε (by positivity)
  refine ⟨E⁻¹, Finset.inv_nonempty_iff.mpr hE, ?_⟩
  have hcard_eq : (E⁻¹).card = E.card := Finset.card_image_of_injective _ inv_injective
  have hstep : ∀ s ∈ Sfin, (E⁻¹.filter fun x ↦ x * s ∉ E⁻¹).card ≤ ((s⁻¹ • E) ∆ E).card :=
    fun s _ ↦ by
      refine Finset.card_le_card_of_injOn (fun x ↦ s⁻¹ * x⁻¹) (fun x hx ↦ ?_)
        (fun _ _ _ _ heq ↦ inv_injective (mul_left_cancel heq))
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_symmDiff]
      have hxinv : x⁻¹ ∈ E := by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_inv.mp hx.1
        simpa [← hyx] using hy
      refine Or.inl ⟨Finset.mem_smul_finset.mpr ⟨x⁻¹, hxinv, rfl⟩, fun hmem ↦ hx.2 ?_⟩
      exact Finset.mem_inv.mpr ⟨s⁻¹ * x⁻¹, hmem, by group⟩
  have hnat : (folnerRightBoundary S E⁻¹).ncard ≤ ∑ s ∈ Sfin, ((s⁻¹ • E) ∆ E).card :=
    (ncard_folnerRightBoundary_le_sum_filter hfin E⁻¹).trans (Finset.sum_le_sum hstep)
  have hreal : ((folnerRightBoundary S E⁻¹).ncard : ℝ) ≤
      ∑ s ∈ Sfin, (((s⁻¹ • E) ∆ E).card : ℝ) := by
    exact_mod_cast hnat
  have hsum_le : ∑ s ∈ Sfin, (((s⁻¹ • E) ∆ E).card : ℝ) ≤ (Sfin.card : ℝ) * (ε * (E.card : ℝ)) :=
    (Finset.sum_le_sum fun s hs ↦ (hEbd s⁻¹ (Finset.mem_image_of_mem _ hs)).le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hmul : (k : ℝ) * ((folnerRightBoundary S E⁻¹).ncard : ℝ) ≤ ((E⁻¹).card : ℝ) := by
    rw [hcard_eq]
    calc (k : ℝ) * ((folnerRightBoundary S E⁻¹).ncard : ℝ)
        ≤ (k : ℝ) * ((Sfin.card : ℝ) * (ε * (E.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (hreal.trans hsum_le) (Nat.cast_nonneg k)
      _ = (((k : ℝ) * (Sfin.card : ℝ)) / ((k : ℝ) * (Sfin.card : ℝ) + 1)) * (E.card : ℝ) := by
          dsimp [ε]; ring
      _ ≤ 1 * (E.card : ℝ) := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = (E.card : ℝ) := one_mul _
  exact_mod_cast hmul

/-- On any infinite group with `TauCeti.HasFoelnerSets G`, `k ≤ PaperLib.Group.foelnerFunction S k`
for every finite symmetric generating set `S` and every `k : ℕ`. -/
theorem le_foelnerFunction_of_hasFoelnerSets_of_infinite [Infinite G] {S : Set G}
    (hfin : S.Finite) (hS : IsSymmetricGeneratingSet S) (hG : TauCeti.HasFoelnerSets G)
    (k : ℕ) : k ≤ foelnerFunction S k :=
  le_foelnerFunction_of_infinite hfin hS (exists_foelner_witness_of_hasFoelnerSets hfin hG k)

end FoelnerFunction

section SubsequenceExponentialBound

variable {G : Type*} [_root_.Group G]

/-- Along any controlled right `S`-Følner sequence `(F n)` on an infinite group, setting
`k n ≍ diam_S(F_{u n})` yields a diverging sequence `(k n)` along an extracted subsequence
`(F (u n))` such that `Føl_{G, S}(k n) ≤ |F_{u n}| ≤ exp(C' · k n)` for every `n`. -/
theorem IsControlledRightFoelnerSeq.exists_foelnerFunction_subseq_le_exp [Infinite G]
    {S : Set G} (hfin : S.Finite) (hS : IsSymmetricGeneratingSet S) {F : ℕ → Finset G}
    (hF : IsControlledRightFoelnerSeq S F) :
    ∃ (u : ℕ → ℕ) (k : ℕ → ℕ), StrictMono u ∧ Tendsto k atTop atTop ∧
      (∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ,
        M * k n ≤ wordDiam S (F (u n)) ∧ wordDiam S (F (u n)) ≤ 2 * M * k n) ∧
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ,
        (foelnerFunction S (k n) : ℝ) ≤ ((F (u n)).card : ℝ) ∧
          ((F (u n)).card : ℝ) ≤ Real.exp (C' * (k n : ℝ)) := by
  -- Step 1: Choose integer scaling `M ≥ max 1 C` and shift index `N` so `diam_S(F_m) ≥ M`.
  obtain ⟨C, _, hCbd⟩ := (isControlledRightFoelnerSeq_iff.mp hF).2
  let M : ℕ := max 1 (Nat.ceil C)
  have hM_one : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := hM_one
  have hCM : C ≤ (M : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 (Nat.ceil C))
  have hS' : IsFiniteSymmGenSet (insert (1 : G) S) := isFiniteSymmGenSet_insert_one hfin hS
  have hF' : IsControlledRightFoelnerSeq (insert (1 : G) S) F :=
    (isControlledRightFoelnerSeq_insert_one S F).mpr hF
  have htend_diam : Tendsto (fun n : ℕ ↦ wordDiam S (F n)) atTop atTop := by
    simpa only [wordDiam_insert_one] using
      hF'.isRightBoundaryFoelnerSeq.tendsto_wordDiam_atTop_of_infinite hS'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_diam.eventually (eventually_ge_atTop M))
  let u : ℕ → ℕ := fun n ↦ n + N
  let k : ℕ → ℕ := fun n ↦ wordDiam S (F (u n)) / M
  have hu : StrictMono u := fun _ _ h ↦ by dsimp [u]; omega
  -- Step 2: Verify `k n → ∞` and the two-sided comparison `M · k n ≤ diam_S(F_{u n}) ≤ 2 M · k n`.
  have hktend : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend_diam.eventually (eventually_ge_atTop (M * K)))
    refine ⟨N₁, fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hM_pos).mpr
      (by rw [mul_comm]; exact hN₁ (u n) (by dsimp [u]; omega))
  have hasym : ∀ n : ℕ, M * k n ≤ wordDiam S (F (u n)) ∧ wordDiam S (F (u n)) ≤ 2 * M * k n :=
    fun n ↦ by
      have hm1 : M * k n ≤ wordDiam S (F (u n)) := Nat.mul_div_le _ M
      have hgeM : M ≤ wordDiam S (F (u n)) := hN (u n) (by dsimp [u]; omega)
      have hk1 : 1 ≤ k n := (Nat.le_div_iff_mul_le hM_pos).mpr (by simpa using hgeM)
      have hlt : wordDiam S (F (u n)) < k n * M + M := Nat.lt_div_mul_add hM_pos
      have hm2 : wordDiam S (F (u n)) ≤ 2 * M * k n := by
        calc wordDiam S (F (u n))
            ≤ k n * M + 1 * M := by omega
          _ ≤ k n * M + k n * M := Nat.add_le_add_left (Nat.mul_le_mul_right M hk1) _
          _ = 2 * M * k n := by ring
      exact ⟨hm1, hm2⟩
  -- Step 3: Deduce `foelnerFunction S (k n) ≤ |F_{u n}|` and the exponential ball-volume bound.
  have hS'_one_le : (1 : ℝ) ≤ ((insert (1 : G) S).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hS'.finite).mpr ⟨1, Set.mem_insert 1 S⟩
  have hlog_nonneg : 0 ≤ Real.log ((insert (1 : G) S).ncard : ℝ) := Real.log_nonneg hS'_one_le
  let C' : ℝ := Real.log ((insert (1 : G) S).ncard : ℝ) * (2 * (M : ℝ))
  refine ⟨u, k, hu, hktend, ⟨M, hM_one, hasym⟩, C',
    mul_nonneg hlog_nonneg (by positivity), fun n ↦ ?_⟩
  constructor
  · have hM_r_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hmul_r : ((k n : ℝ) * ((folnerRightBoundary S (F (u n))).ncard : ℝ)) * (M : ℝ) ≤
        ((F (u n)).card : ℝ) * (M : ℝ) := by
      have hdiam_le_r : ((M : ℝ) * (k n : ℝ)) ≤ (wordDiam S (F (u n)) : ℝ) := by
        exact_mod_cast (hasym n).1
      calc ((k n : ℝ) * ((folnerRightBoundary S (F (u n))).ncard : ℝ)) * (M : ℝ)
          = ((folnerRightBoundary S (F (u n))).ncard : ℝ) * ((M : ℝ) * (k n : ℝ)) := by ring
        _ ≤ ((folnerRightBoundary S (F (u n))).ncard : ℝ) * (wordDiam S (F (u n)) : ℝ) :=
            mul_le_mul_of_nonneg_left hdiam_le_r (Nat.cast_nonneg _)
        _ ≤ C * ((F (u n)).card : ℝ) := (hCbd (u n)).2
        _ ≤ (M : ℝ) * ((F (u n)).card : ℝ) := mul_le_mul_of_nonneg_right hCM (Nat.cast_nonneg _)
        _ = ((F (u n)).card : ℝ) * (M : ℝ) := by ring
    have hbd_nat : k n * (folnerRightBoundary S (F (u n))).ncard ≤ (F (u n)).card := by
      exact_mod_cast le_of_mul_le_mul_right hmul_r hM_r_pos
    exact_mod_cast foelnerFunction_le_card (hF.nonempty (u n)) hbd_nat
  · have hexp_diam := card_le_exp_wordDiam_of_isSymmetricGeneratingSet hfin hS (hF.nonempty (u n))
    have hdiam2_r : (wordDiam S (F (u n)) : ℝ) ≤ 2 * (M : ℝ) * (k n : ℝ) := by
      exact_mod_cast (hasym n).2
    refine hexp_diam.trans (Real.exp_le_exp.mpr ?_)
    calc Real.log ((insert (1 : G) S).ncard : ℝ) * (wordDiam S (F (u n)) : ℝ)
        ≤ Real.log ((insert (1 : G) S).ncard : ℝ) * (2 * (M : ℝ) * (k n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiam2_r hlog_nonneg
      _ = C' * (k n : ℝ) := by dsimp [C']; ring

/-- A subset `S ⊆ G` has **superexponential Følner function** if for every `C : ℝ`, eventually
`exp(C · k) < Føl_{G, S}(k)` as `k → ∞`. The strict comparison against `exp(C · k) > 0`
automatically excludes the `sInf ∅ = 0` default value. -/
def HasSuperexponentialFoelnerFunction (S : Set G) : Prop :=
  ∀ C : ℝ, ∀ᶠ k : ℕ in atTop, Real.exp (C * (k : ℝ)) < (foelnerFunction S k : ℝ)

/-- Unfolding identity for `PaperLib.Group.HasSuperexponentialFoelnerFunction`. -/
theorem hasSuperexponentialFoelnerFunction_def (S : Set G) :
    HasSuperexponentialFoelnerFunction S =
      (∀ C : ℝ, ∀ᶠ k : ℕ in atTop, Real.exp (C * (k : ℝ)) < (foelnerFunction S k : ℝ)) := by
  rfl

/-- Characterization of `PaperLib.Group.HasSuperexponentialFoelnerFunction`. -/
theorem hasSuperexponentialFoelnerFunction_iff {S : Set G} :
    HasSuperexponentialFoelnerFunction S ↔
      ∀ C : ℝ, ∀ᶠ k : ℕ in atTop, Real.exp (C * (k : ℝ)) < (foelnerFunction S k : ℝ) := by
  rfl

/-- Projection from `PaperLib.Group.HasSuperexponentialFoelnerFunction` at an arbitrary exponential
rate `C : ℝ`. -/
theorem HasSuperexponentialFoelnerFunction.eventually_exp_lt {S : Set G}
    (h : HasSuperexponentialFoelnerFunction S) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, Real.exp (C * (k : ℝ)) < (foelnerFunction S k : ℝ) :=
  h C

/-- No finite group can have a superexponential Følner function. -/
theorem not_hasSuperexponentialFoelnerFunction_of_finite [Finite G] (S : Set G) :
    ¬ HasSuperexponentialFoelnerFunction S := by
  intro hsup
  obtain ⟨K, hK⟩ := exists_nat_gt (Nat.card G)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsup 1)
  let k : ℕ := max N K
  have hlt : Real.exp ((1 : ℝ) * (k : ℝ)) < (foelnerFunction S k : ℝ) := hN k (le_max_left N K)
  have hle : (foelnerFunction S k : ℝ) ≤ (Nat.card G : ℝ) := by
    exact_mod_cast foelnerFunction_le_card_of_finite S k
  have hlin : (k : ℝ) < Real.exp (k : ℝ) := by
    linarith [Real.add_one_le_exp (k : ℝ)]
  have hk_gt : (Nat.card G : ℝ) < (k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hK (le_max_right N K)
  rw [one_mul] at hlt
  linarith

/-- Generator invariance / subset comparison of superexponential Følner growth on groups admitting
counting-measure Følner sets (`TauCeti.HasFoelnerSets G`): if a finite subset `S₁` has
superexponential Følner function, so does any finite symmetric generating set `S₂`. -/
theorem HasSuperexponentialFoelnerFunction.of_isSymmetricGeneratingSet {S₁ S₂ : Set G}
    (hS₁fin : S₁.Finite) (hS₂fin : S₂.Finite) (hS₂ : IsSymmetricGeneratingSet S₂)
    (hG : TauCeti.HasFoelnerSets G) (hsup : HasSuperexponentialFoelnerFunction S₁) :
    HasSuperexponentialFoelnerFunction S₂ := by
  obtain ⟨K, hKpos, hbd⟩ :=
    IsSymmetricGeneratingSet.exists_ncard_folnerRightBoundary_le hS₁fin hS₂fin hS₂
  intro C
  have hC0 : ∀ᶠ m : ℕ in atTop,
      Real.exp ((max C 0 * (2 * (K : ℝ))) * (m : ℝ)) < (foelnerFunction S₁ m : ℝ) :=
    hsup _
  obtain ⟨M, hM⟩ := eventually_atTop.mp hC0
  refine eventually_atTop.mpr ⟨max (K * M) K, fun k hk ↦ ?_⟩
  let m : ℕ := k / K
  have hm_ge_M : M ≤ m := (Nat.le_div_iff_mul_le hKpos).mpr
    (by rw [mul_comm]; exact (le_max_left (K * M) K).trans hk)
  have hm_ge_1 : 1 ≤ m := (Nat.le_div_iff_mul_le hKpos).mpr
    (by rw [one_mul]; exact (le_max_right (K * M) K).trans hk)
  have hKmk : K * m ≤ k := Nat.mul_div_le k K
  have hk_lt_2Km : k ≤ 2 * (K * m) := by
    have hlt : k < m * K + K := Nat.lt_div_mul_add hKpos
    calc k ≤ m * K + 1 * K := by omega
      _ ≤ m * K + m * K := Nat.add_le_add_left (Nat.mul_le_mul_right K hm_ge_1) _
      _ = 2 * (K * m) := by ring
  obtain ⟨F, hF, hFbd, hFcard⟩ := exists_card_eq_foelnerFunction_of_exists
    (exists_foelner_witness_of_hasFoelnerSets hS₂fin hG k)
  have hFbd₁ : m * (folnerRightBoundary S₁ F).ncard ≤ F.card := by
    calc m * (folnerRightBoundary S₁ F).ncard
        ≤ m * (K * (folnerRightBoundary S₂ F).ncard) := Nat.mul_le_mul_left m (hbd F)
      _ = (K * m) * (folnerRightBoundary S₂ F).ncard := by ring
      _ ≤ k * (folnerRightBoundary S₂ F).ncard := Nat.mul_le_mul_right _ hKmk
      _ ≤ F.card := hFbd
  have hfol_le : (foelnerFunction S₁ m : ℝ) ≤ (foelnerFunction S₂ k : ℝ) := by
    exact_mod_cast (foelnerFunction_le_card hF hFbd₁).trans_eq hFcard
  have hexp_le : C * (k : ℝ) ≤ (max C 0 * (2 * (K : ℝ))) * (m : ℝ) := by
    have hk_r : (k : ℝ) ≤ 2 * ((K : ℝ) * (m : ℝ)) := by exact_mod_cast hk_lt_2Km
    calc C * (k : ℝ)
        ≤ max C 0 * (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg k)
      _ ≤ max C 0 * (2 * ((K : ℝ) * (m : ℝ))) := mul_le_mul_of_nonneg_left hk_r (le_max_right C 0)
      _ = (max C 0 * (2 * (K : ℝ))) * (m : ℝ) := by ring
  exact (Real.exp_le_exp.mpr hexp_le).trans_lt ((hM m hm_ge_M).trans_le hfol_le)

/-- Any group admitting a finite symmetric generating set `S` with superexponential Følner function
cannot admit a controlled Følner sequence. -/
theorem HasSuperexponentialFoelnerFunction.not_hasControlledFoelnerSeq {S : Set G}
    (hfin : S.Finite) (hS : IsSymmetricGeneratingSet S)
    (hsup : HasSuperexponentialFoelnerFunction S) :
    ¬ HasControlledFoelnerSeq G := by
  intro hctrl
  by_cases hGfin : Finite G
  · exact not_hasSuperexponentialFoelnerFunction_of_finite S hsup
  have : Infinite G := not_finite_iff_infinite.mp hGfin
  obtain ⟨F, hF⟩ :=
    HasControlledFoelnerSeq.exists_isControlledRightFoelnerSeq hctrl hfin hS
  obtain ⟨_, k, _, hktend, _, C', _, hbd⟩ :=
    IsControlledRightFoelnerSeq.exists_foelnerFunction_subseq_le_exp hfin hS hF
  obtain ⟨n, hn⟩ := (hktend.eventually (hsup C')).exists
  exact absurd hn (not_lt.mpr ((hbd n).1.trans (hbd n).2))

end SubsequenceExponentialBound

section Witnesses

private noncomputable def intBox (k : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Icc (-(k + 1 : ℤ)) (k + 1 : ℤ)).map Multiplicative.ofAdd.toEmbedding

private lemma mem_intBox_iff (k : ℕ) (x : Multiplicative ℤ) :
    x ∈ intBox k ↔
      -(k + 1 : ℤ) ≤ Multiplicative.toAdd x ∧ Multiplicative.toAdd x ≤ (k + 1 : ℤ) := by
  simp only [intBox, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Icc]
  exact ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨Multiplicative.toAdd x, hx, ofAdd_toAdd x⟩⟩

private lemma intBox_nonempty (k : ℕ) : (intBox k).Nonempty :=
  ⟨1, (mem_intBox_iff k 1).mpr ⟨by simp only [toAdd_one]; omega, by simp only [toAdd_one]; omega⟩⟩

private lemma card_intBox (k : ℕ) : (intBox k).card = 2 * k + 3 := by
  rw [intBox, Finset.card_map, Int.card_Icc]
  omega

private lemma folnerRightBoundary_intBox_ncard_le (k : ℕ) :
    (folnerRightBoundary intSymmGenSet (intBox k)).ncard ≤ 2 := by
  let bd : Finset (Multiplicative ℤ) :=
    {Multiplicative.ofAdd (-(k + 1 : ℤ)), Multiplicative.ofAdd (k + 1 : ℤ)}
  have hsub : folnerRightBoundary intSymmGenSet (intBox k) ⊆ (bd : Set (Multiplicative ℤ)) := by
    intro x hx
    obtain ⟨hxB, s, hs, hxs⟩ := mem_folnerRightBoundary_iff.mp hx
    obtain ⟨hx1, hx2⟩ := (mem_intBox_iff k x).mp hxB
    rw [mem_intBox_iff, toAdd_mul] at hxs
    have hs_bd : -1 ≤ Multiplicative.toAdd s ∧ Multiplicative.toAdd s ≤ 1 := by
      rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
    have hcases : Multiplicative.toAdd x = -(k + 1 : ℤ) ∨
        Multiplicative.toAdd x = (k + 1 : ℤ) := by
      omega
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h | h
    · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h))
    · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h))
  exact (Set.ncard_le_ncard hsub bd.finite_toSet).trans
    ((Set.ncard_coe_finset bd).symm ▸ Finset.card_le_two)

/-- Positive linear-growth witness: on `Multiplicative ℤ`,
`PaperLib.Group.foelnerFunction Group.intSymmGenSet k ≤ 2 * k + 3` for every `k : ℕ`. -/
theorem foelnerFunction_intSymmGenSet_le (k : ℕ) :
    foelnerFunction intSymmGenSet k ≤ 2 * k + 3 := by
  have hbd : k * (folnerRightBoundary intSymmGenSet (intBox k)).ncard ≤ (intBox k).card := by
    rw [card_intBox]
    exact (Nat.mul_le_mul_left k (folnerRightBoundary_intBox_ncard_le k)).trans (by omega)
  exact (foelnerFunction_le_card (intBox_nonempty k) hbd).trans_eq (card_intBox k)

/-- Witness showing `Group.intSymmGenSet` does not have a superexponential Følner function on
`Multiplicative ℤ`. -/
theorem not_hasSuperexponentialFoelnerFunction_intSymmGenSet :
    ¬ HasSuperexponentialFoelnerFunction intSymmGenSet := by
  intro hsup
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsup 1)
  let k : ℕ := max N 10
  have hlt : Real.exp ((1 : ℝ) * (k : ℝ)) < (foelnerFunction intSymmGenSet k : ℝ) :=
    hN k (le_max_left N 10)
  have hlin : (foelnerFunction intSymmGenSet k : ℝ) ≤ 2 * (k : ℝ) + 3 := by
    exact_mod_cast foelnerFunction_intSymmGenSet_le k
  have hexp_sum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) 3
  have hpoly : 1 + (k : ℝ) + (k : ℝ) ^ 2 / 2 ≤ Real.exp (k : ℝ) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hexp_sum
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N 10
  rw [one_mul] at hlt
  nlinarith

end Witnesses

end PaperLib.Group
