module

public import PaperLib.GroupTheory.Geometric.MixedIdentity.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import PaperLib.GroupTheory.Presentation.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.GroupTheory.FreeGroup.Syllables

/-!
# Selfless Groups and Subexponential MIF Complexity Growth

This module develops the theory of selfless groups (in the sense of Robert,
Amrutam–Gao–Patchell, and Bradford–Sisto), proved under standard Lean axioms:

- **Selfless groups (`PaperLib.Group.IsSelflessWith`, `PaperLib.Group.IsSelfless`)**: a group $G$
  is selfless with respect to a subset $S \subseteq G$ if there exists a bounding function
  $f : \mathbb{N} \to \mathbb{R}$ with $\liminf_{n \to \infty} f(n)^{1/n} = 1$ and, for each
  $n \in \mathbb{N}$, a homomorphism $\varphi_n : G ∗ \mathbb{Z} \to G$ restricting to the
  identity on $G$, injective on the ball of words of `mifAlphabet S`-word length at most $n$ in
  $\langle \mathrm{mifAlphabet}(S) \rangle$, and mapping that ball into $\langle S \rangle$ with
  $S$-word length at most $f(n)$. A group $G$ is selfless if it is selfless with respect to some
  finite generating set.
- **Generating-set and isomorphism invariance**: being selfless with respect to $S$ is
  independent of the choice of finite generating set
  (`PaperLib.Group.IsSelflessWith.of_finite_closure`,
  `PaperLib.Group.IsSelfless.iff_isSelflessWith`), and selflessness is invariant under group
  isomorphisms (`PaperLib.MulEquiv.isSelfless_iff`).
- **MIF property and Bradford–Sisto growth obstruction**: every selfless group is
  mixed-identity-free (`PaperLib.Group.IsSelfless.isMixedIdentityFree`), and its MIF complexity
  growth is bounded by a function $f$ with $\liminf_{n \to \infty} f(n)^{1/n} = 1$
  (`PaperLib.Group.IsSelflessWith.exists_mifGrowth_le`), yielding the obstruction
  `PaperLib.Group.IsSelfless.not_of_eventually_exp_le_mifGrowth` against exponential MIF growth.
- **Positive and negative witnesses**: trivial groups
  (`PaperLib.Group.not_isSelfless_of_subsingleton`), nontrivial abelian groups
  (`PaperLib.Group.not_isSelfless_of_abelian`), and `Multiplicative ℤ`
  (`PaperLib.Group.not_isSelfless_int`) fail `PaperLib.Group.IsSelfless`, whereas the rank-$2$
  free group `FreeGroup (Fin 2)` is selfless (`PaperLib.Group.isSelfless_freeGroup_fin_two`).

## Main definitions

- `PaperLib.Group.IsSelflessWith`, `PaperLib.Group.IsSelfless`.

## Main results

- `PaperLib.Group.isSelflessWith_def`, `PaperLib.Group.isSelflessWith_iff`,
  `PaperLib.Group.isSelfless_def`, `PaperLib.Group.isSelfless_iff`,
  `PaperLib.Group.IsSelflessWith.one_le_of_pos`.
- `PaperLib.Group.IsSelflessWith.of_finite_closure`,
  `PaperLib.Group.IsSelfless.iff_isSelflessWith`, `PaperLib.MulEquiv.isSelfless_iff`.
- `PaperLib.Group.IsSelfless.isMixedIdentityFree`,
  `PaperLib.Group.IsSelflessWith.exists_mifGrowth_le`,
  `PaperLib.Group.IsSelfless.not_of_eventually_exp_le_mifGrowth`.
- `PaperLib.Group.not_isSelfless_of_subsingleton`, `PaperLib.Group.not_isSelfless_of_abelian`,
  `PaperLib.Group.not_isSelfless_int`, `PaperLib.Group.isSelfless_freeGroup_fin_two`.

## References

* L. Robert, *Selfless $C^*$-algebras*, Advances in Mathematics (2025),
  doi:10.1016/j.aim.2025.110409.
* M. Hull and D. Osin, *Transitivity degrees of countable groups and acylindrical hyperbolicity*,
  Israel J. Math. 216 (2016), 307–353, doi:10.1007/s11856-016-1411-9.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (2001, reprint of 1977 ed.),
  Classics in Mathematics, Springer-Verlag, Berlin, doi:10.1007/978-3-642-61896-3.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag, New York, 1982,
  doi:10.1007/978-1-4684-0128-8.
-/

public section

open scoped Monoid.Coprod

namespace PaperLib

namespace Group

open _root_.Group

section Definitions

/-- A group $G$ is *selfless with respect to* $S \subseteq G$ if there exists $f : \mathbb{N} \to
\mathbb{R}$ with $\liminf_{n \to \infty} f(n)^{1/n} = 1$ such that for every $n \in \mathbb{N}$,
there is a homomorphism $\varphi : G ∗ \mathbb{Z} \to G$ restricting to the identity on $G$,
injective on $\{w \in \langle \mathrm{mifAlphabet}(S) \rangle : |w|_{\mathrm{mifAlphabet}(S)}
\le n\}$, and sending every such $w$ into $\langle S \rangle$ with $| \varphi(w) |_S \le f(n)$. -/
@[expose] def IsSelflessWith {G : Type*} [_root_.Group G] (S : Set G) : Prop :=
  ∃ f : ℕ → ℝ,
    Filter.liminf (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) Filter.atTop = 1 ∧
    ∀ n : ℕ, ∃ φ : G ∗ Multiplicative ℤ →* G,
      φ.comp Monoid.Coprod.inl = MonoidHom.id G ∧
      Set.InjOn φ
        { w : G ∗ Multiplicative ℤ |
          w ∈ Subgroup.closure (mifAlphabet S) ∧ wordLength (mifAlphabet S) w ≤ n } ∧
      ∀ w, w ∈ Subgroup.closure (mifAlphabet S) → wordLength (mifAlphabet S) w ≤ n →
        φ w ∈ Subgroup.closure S ∧ (wordLength S (φ w) : ℝ) ≤ f n

/-- Definitional unfolding of `PaperLib.Group.IsSelflessWith`. -/
lemma isSelflessWith_def {G : Type*} [_root_.Group G] (S : Set G) :
    IsSelflessWith S =
      (∃ f : ℕ → ℝ,
        Filter.liminf (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) Filter.atTop = 1 ∧
        ∀ n : ℕ, ∃ φ : G ∗ Multiplicative ℤ →* G,
          φ.comp Monoid.Coprod.inl = MonoidHom.id G ∧
          Set.InjOn φ
            { w : G ∗ Multiplicative ℤ |
              w ∈ Subgroup.closure (mifAlphabet S) ∧ wordLength (mifAlphabet S) w ≤ n } ∧
          ∀ w, w ∈ Subgroup.closure (mifAlphabet S) → wordLength (mifAlphabet S) w ≤ n →
            φ w ∈ Subgroup.closure S ∧ (wordLength S (φ w) : ℝ) ≤ f n) := rfl

/-- Logical characterization of `PaperLib.Group.IsSelflessWith`. -/
lemma isSelflessWith_iff {G : Type*} [_root_.Group G] {S : Set G} :
    IsSelflessWith S ↔
      ∃ f : ℕ → ℝ,
        Filter.liminf (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) Filter.atTop = 1 ∧
        ∀ n : ℕ, ∃ φ : G ∗ Multiplicative ℤ →* G,
          φ.comp Monoid.Coprod.inl = MonoidHom.id G ∧
          Set.InjOn φ
            { w : G ∗ Multiplicative ℤ |
              w ∈ Subgroup.closure (mifAlphabet S) ∧ wordLength (mifAlphabet S) w ≤ n } ∧
          ∀ w, w ∈ Subgroup.closure (mifAlphabet S) → wordLength (mifAlphabet S) w ≤ n →
            φ w ∈ Subgroup.closure S ∧ (wordLength S (φ w) : ℝ) ≤ f n := Iff.rfl

/-- A group $G$ is *selfless* if it is selfless with respect to some finite generating set
$S \subseteq G$. -/
@[expose] def IsSelfless (G : Type*) [_root_.Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ IsSelflessWith S

/-- Definitional unfolding of `PaperLib.Group.IsSelfless`. -/
lemma isSelfless_def (G : Type*) [_root_.Group G] :
    IsSelfless G =
      (∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ IsSelflessWith S) := rfl

/-- Logical characterization of `PaperLib.Group.IsSelfless`. -/
@[grind =] lemma isSelfless_iff {G : Type*} [_root_.Group G] :
    IsSelfless G ↔ ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ IsSelflessWith S := Iff.rfl

end Definitions

section GeneratingSetIndependence

private lemma mixedIdentityGen_ne_one {G : Type*} [_root_.Group G] :
    (mixedIdentityGen : G ∗ Multiplicative ℤ) ≠ 1 := by
  rw [mixedIdentityGen_def, ← map_one (Monoid.Coprod.inr : Multiplicative ℤ →* _),
    Monoid.Coprod.inr_injective.ne_iff]
  decide

private lemma isCoboundedUnder_ge_of_liminf_eq_one {u : ℕ → ℝ}
    (hlim : Filter.liminf u Filter.atTop = 1) :
    Filter.atTop.IsCoboundedUnder (· ≥ ·) u := by
  by_contra hnot
  have hzero : Filter.liminf u Filter.atTop = 0 := by
    rw [Filter.liminf_eq]
    exact Real.sSup_of_not_bddAbove hnot
  linarith

/-- For any witness $(f, (\varphi_n))$ of `PaperLib.Group.IsSelflessWith S`, injectivity on the
ball of radius $n \ge 1$ separates `PaperLib.Group.mixedIdentityGen` from $1$, forcing $1 \le f(n)$
and $1 \le f(n)^{1/n}$. -/
lemma IsSelflessWith.one_le_of_pos {G : Type*} [_root_.Group G] {S : Set G} {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, ∃ φ : G ∗ Multiplicative ℤ →* G,
      φ.comp Monoid.Coprod.inl = MonoidHom.id G ∧
      Set.InjOn φ
        { w : G ∗ Multiplicative ℤ |
          w ∈ Subgroup.closure (mifAlphabet S) ∧ wordLength (mifAlphabet S) w ≤ n } ∧
      ∀ w, w ∈ Subgroup.closure (mifAlphabet S) → wordLength (mifAlphabet S) w ≤ n →
        φ w ∈ Subgroup.closure S ∧ (wordLength S (φ w) : ℝ) ≤ f n)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ f n ∧ 1 ≤ (f n) ^ ((n : ℝ)⁻¹) := by
  obtain ⟨φ, _, hinj, hbd⟩ := hf n
  have hgen_mem : (mixedIdentityGen : G ∗ Multiplicative ℤ) ∈ mifAlphabet S :=
    mem_mifAlphabet_iff.mpr (Or.inl rfl)
  have hgen_cl : (mixedIdentityGen : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S) :=
    Subgroup.subset_closure hgen_mem
  have hgen_len : wordLength (mifAlphabet S) (mixedIdentityGen : G ∗ Multiplicative ℤ) ≤ n :=
    (wordLength_le_one_of_mem hgen_mem).trans hn
  have h1_cl : (1 : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S) := Subgroup.one_mem _
  have h1_len : wordLength (mifAlphabet S) (1 : G ∗ Multiplicative ℤ) ≤ n := by
    simp
  have hne : φ (mixedIdentityGen : G ∗ Multiplicative ℤ) ≠ 1 := by
    rw [← map_one φ]
    exact fun heq ↦ mixedIdentityGen_ne_one (hinj ⟨hgen_cl, hgen_len⟩ ⟨h1_cl, h1_len⟩ heq)
  obtain ⟨hφ_cl, hφ_bd⟩ := hbd mixedIdentityGen hgen_cl hgen_len
  have hlen_pos : 1 ≤ wordLength S (φ mixedIdentityGen) := by
    by_contra! hlt
    have h0 : wordLength S (φ mixedIdentityGen) = 0 := Nat.lt_one_iff.mp hlt
    exact hne ((wordLength_eq_zero_iff hφ_cl).mp h0)
  have hfn : 1 ≤ f n :=
    le_trans (by exact_mod_cast hlen_pos) hφ_bd
  exact ⟨hfn, Real.one_le_rpow hfn (by positivity)⟩

/-- Being selfless with respect to a finite generating set is independent of the choice of finite
generating set. -/
theorem IsSelflessWith.of_finite_closure {G : Type*} [_root_.Group G] {S₁ S₂ : Set G}
    (hS₁ : S₁.Finite) (hgen₁ : Subgroup.closure S₁ = ⊤)
    (hS₂ : S₂.Finite) (hgen₂ : Subgroup.closure S₂ = ⊤)
    (h : IsSelflessWith S₁) : IsSelflessWith S₂ := by
  classical
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_wordLength_le_mul_wordLength hgen₁ hS₁ hgen₂
  have hgen₁' : Subgroup.closure (mifAlphabet S₁) = ⊤ := closure_mifAlphabet_eq_top hgen₁
  have hgen₂' : Subgroup.closure (mifAlphabet S₂) = ⊤ := closure_mifAlphabet_eq_top hgen₂
  obtain ⟨K₂, hK₂_pos, hK₂⟩ :=
    exists_wordLength_le_mul_wordLength hgen₂' (finite_mifAlphabet hS₂) hgen₁'
  let C : ℕ := max K₁ K₂
  have hC_pos : 0 < C := lt_of_lt_of_le hK₁_pos (le_max_left _ _)
  have hC₁ : ∀ g : G, wordLength S₂ g ≤ C * wordLength S₁ g := fun g ↦
    (hK₁ g).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hC₂ : ∀ w : G ∗ Multiplicative ℤ,
      wordLength (mifAlphabet S₁) w ≤ C * wordLength (mifAlphabet S₂) w := fun w ↦
    (hK₂ w).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  obtain ⟨f₁, hlim₁, hφ₁⟩ := h
  let u₁ : ℕ → ℝ := fun m ↦ (f₁ m) ^ ((m : ℝ)⁻¹)
  have hIco_ne : ∀ n : ℕ, (Finset.Ico (C * n) (C * (n + 1))).Nonempty := fun n ↦
    ⟨C * n, Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩⟩
  let mChoice : ℕ → ℕ := fun n ↦
    (Finset.exists_min_image (Finset.Ico (C * n) (C * (n + 1))) u₁ (hIco_ne n)).choose
  have hmChoice_spec : ∀ n : ℕ, mChoice n ∈ Finset.Ico (C * n) (C * (n + 1)) ∧
      ∀ k ∈ Finset.Ico (C * n) (C * (n + 1)), u₁ (mChoice n) ≤ u₁ k := fun n ↦
    (Finset.exists_min_image (Finset.Ico (C * n) (C * (n + 1))) u₁ (hIco_ne n)).choose_spec
  let f₂ : ℕ → ℝ := fun n ↦ if n = 0 then (C : ℝ) * f₁ 0 else (C : ℝ) * f₁ (mChoice n)
  let u₂ : ℕ → ℝ := fun n ↦ (f₂ n) ^ ((n : ℝ)⁻¹)
  have hu₂_ge_one : ∀ n : ℕ, 1 ≤ n → 1 ≤ u₂ n := by
    intro n hn
    have hm_ge : 1 ≤ mChoice n := by
      have hmem := Finset.mem_Ico.mp (hmChoice_spec n).1
      nlinarith
    have hf₁_ge : 1 ≤ f₁ (mChoice n) := (IsSelflessWith.one_le_of_pos hφ₁ hm_ge).1
    have hC_ge : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_pos
    have hf₂_ge : 1 ≤ f₂ n := by
      dsimp only [f₂]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp hn))]
      exact one_le_mul_of_one_le_of_one_le hC_ge hf₁_ge
    exact Real.one_le_rpow hf₂_ge (by positivity)
  have hu₂_bound : ∀ {m : ℕ}, C ≤ m →
      u₂ (m / C) ≤ (C : ℝ) ^ (((m / C : ℕ) : ℝ)⁻¹) * (u₁ m) ^ (2 * (C : ℝ)) := by
    intro m hmC
    set n : ℕ := m / C
    have hn_pos : 1 ≤ n := Nat.div_pos hmC hC_pos
    have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn_pos
    have hm_mem : m ∈ Finset.Ico (C * n) (C * (n + 1)) := by
      rw [Finset.mem_Ico]
      exact ⟨Nat.mul_div_le m C, Nat.lt_mul_div_succ m hC_pos⟩
    have hmin : u₁ (mChoice n) ≤ u₁ m := (hmChoice_spec n).2 m hm_mem
    have hm_ge : 1 ≤ mChoice n := by
      have hmem := Finset.mem_Ico.mp (hmChoice_spec n).1
      nlinarith
    obtain ⟨hf₁_ge, hu₁_ge⟩ := IsSelflessWith.one_le_of_pos hφ₁ hm_ge
    have hf₁_pos : 0 < f₁ (mChoice n) := lt_of_lt_of_le zero_lt_one hf₁_ge
    have hm_lt : mChoice n < C * (n + 1) := (Finset.mem_Ico.mp (hmChoice_spec n).1).2
    have hratio_le : (mChoice n : ℝ) / (n : ℝ) ≤ 2 * (C : ℝ) := by
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      rw [div_le_iff₀ hn_real_pos]
      have hnat : mChoice n ≤ 2 * C * n := by
        have : C * (n + 1) ≤ C * (2 * n) := Nat.mul_le_mul_left C (by omega)
        nlinarith
      exact_mod_cast hnat
    have hu₂_eq : u₂ n = (C : ℝ) ^ ((n : ℝ)⁻¹) *
        (u₁ (mChoice n)) ^ ((mChoice n : ℝ) / (n : ℝ)) := by
      have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := by positivity
      have hm_ne : (mChoice n : ℝ) ≠ 0 := by positivity
      have hf₁_nonneg : 0 ≤ f₁ (mChoice n) := zero_le_one.trans hf₁_ge
      dsimp only [u₂, f₂, u₁]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn_ne), Real.mul_rpow hC_nonneg hf₁_nonneg]
      congr 1
      rw [← Real.rpow_mul hf₁_nonneg, div_eq_mul_inv]
      congr 2
      field_simp
    rw [hu₂_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (u₁ (mChoice n)) ^ ((mChoice n : ℝ) / (n : ℝ))
          ≤ (u₁ (mChoice n)) ^ (2 * (C : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hu₁_ge hratio_le
      _ ≤ (u₁ m) ^ (2 * (C : ℝ)) :=
        Real.rpow_le_rpow (zero_le_one.trans hu₁_ge) hmin (by positivity)
  have hu₂_freq : ∀ y : ℝ, 1 < y → ∃ᶠ n in Filter.atTop, u₂ n ≤ y := by
    intro y hy
    let z : ℝ := (1 + y) / 2
    have hz1 : 1 < z := by dsimp only [z]; linarith
    have hzy : z < y := by dsimp only [z]; linarith
    have hyz : 1 < y / z := (one_lt_div (zero_lt_one.trans hz1)).mpr hzy
    let b : ℝ := z ^ ((2 * (C : ℝ))⁻¹)
    have hb1 : 1 < b := Real.one_lt_rpow hz1 (by positivity)
    have hC_tend : Filter.Tendsto (fun n : ℕ ↦ (C : ℝ) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds 1) := by
      have hbase := (Real.continuousAt_const_rpow (a := (C : ℝ)) (b := (0 : ℝ))
        (by positivity)).tendsto.comp tendsto_inv_atTop_nhds_zero_nat
      simpa only [Function.comp_def, Real.rpow_zero] using hbase
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hC_tend.eventually (Iic_mem_nhds hyz))
    have hfreq₁ : ∃ᶠ m in Filter.atTop, u₁ m < b :=
      Filter.frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_liminf_eq_one hlim₁)
        (hlim₁.symm ▸ hb1)
    rw [Filter.frequently_atTop] at hfreq₁ ⊢
    intro N
    obtain ⟨m, hm_ge, hm_lt⟩ := hfreq₁ (max C (C * max N (max N₀ 1)))
    have hmC : C ≤ m := (le_max_left _ _).trans hm_ge
    have hm_div : max N (max N₀ 1) ≤ m / C :=
      (Nat.le_div_iff_mul_le hC_pos).mpr (by
        have h1 : C * max N (max N₀ 1) ≤ m := (le_max_right _ _).trans hm_ge
        simpa [Nat.mul_comm] using h1)
    have hn_ge_N : N ≤ m / C := (le_max_left _ _).trans hm_div
    have hn_ge_N₀ : N₀ ≤ m / C := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_div
    have hm_ge1 : 1 ≤ m := hC_pos.trans_le hmC
    have hu₁_nonneg : 0 ≤ u₁ m :=
      zero_le_one.trans (IsSelflessWith.one_le_of_pos hφ₁ hm_ge1).2
    have hpow_le : (u₁ m) ^ (2 * (C : ℝ)) ≤ z := by
      calc
        (u₁ m) ^ (2 * (C : ℝ)) ≤ b ^ (2 * (C : ℝ)) :=
          Real.rpow_le_rpow hu₁_nonneg hm_lt.le (by positivity)
        _ = z := by
          dsimp only [b]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hC_le : (C : ℝ) ^ (((m / C : ℕ) : ℝ)⁻¹) ≤ y / z := hN₀ (m / C) hn_ge_N₀
    refine ⟨m / C, hn_ge_N, (hu₂_bound hmC).trans ?_⟩
    calc
      (C : ℝ) ^ (((m / C : ℕ) : ℝ)⁻¹) * (u₁ m) ^ (2 * (C : ℝ))
          ≤ (y / z) * z := mul_le_mul hC_le hpow_le (by positivity) (by positivity)
      _ = y := div_mul_cancel₀ y (by dsimp only [z]; linarith)
  have hu₂_cobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) u₂ :=
    Filter.IsCoboundedUnder.of_frequently_le (hu₂_freq 2 (by norm_num))
  have hu₂_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·) u₂ :=
    ⟨1, Filter.eventually_atTop.mpr ⟨1, hu₂_ge_one⟩⟩
  have hlim₂ : Filter.liminf u₂ Filter.atTop = 1 := by
    refine le_antisymm ?_ (Filter.le_liminf_of_le hu₂_cobdd
      (Filter.eventually_atTop.mpr ⟨1, hu₂_ge_one⟩))
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    exact Filter.liminf_le_of_frequently_le (hu₂_freq y hy) hu₂_bdd
  refine ⟨f₂, hlim₂, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    obtain ⟨φ, hcomp, _, hbd⟩ := hφ₁ 0
    have h1_cl₁ : (1 : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S₁) :=
      Subgroup.one_mem _
    have h1_len₁ : wordLength (mifAlphabet S₁) (1 : G ∗ Multiplicative ℤ) ≤ 0 := by simp
    have hf₁0 : 0 ≤ f₁ 0 := by
      have h0 := (hbd 1 h1_cl₁ h1_len₁).2
      simp only [map_one, wordLength_one, Nat.cast_zero] at h0
      exact h0
    refine ⟨φ, hcomp, ?_, fun w hwcl hwlen ↦ ?_⟩
    · intro w₁ hw₁ w₂ hw₂ _
      have hw₁_eq : w₁ = 1 := (wordLength_eq_zero_iff hw₁.1).mp (Nat.eq_zero_of_le_zero hw₁.2)
      have hw₂_eq : w₂ = 1 := (wordLength_eq_zero_iff hw₂.1).mp (Nat.eq_zero_of_le_zero hw₂.2)
      exact hw₁_eq.trans hw₂_eq.symm
    · have hw_eq : w = 1 := (wordLength_eq_zero_iff hwcl).mp (Nat.eq_zero_of_le_zero hwlen)
      rw [hw_eq, map_one]
      refine ⟨Subgroup.one_mem _, ?_⟩
      simp only [wordLength_one, Nat.cast_zero, f₂, ↓reduceIte]
      exact mul_nonneg (by positivity) hf₁0
  · obtain ⟨φ, hcomp, hinj, hbd⟩ := hφ₁ (mChoice n)
    have hball : { w : G ∗ Multiplicative ℤ |
        w ∈ Subgroup.closure (mifAlphabet S₂) ∧ wordLength (mifAlphabet S₂) w ≤ n } ⊆
        { w : G ∗ Multiplicative ℤ |
          w ∈ Subgroup.closure (mifAlphabet S₁) ∧ wordLength (mifAlphabet S₁) w ≤ mChoice n } := by
      intro w hw
      refine ⟨hgen₁' ▸ Subgroup.mem_top w, ?_⟩
      have hm_ge : C * n ≤ mChoice n := (Finset.mem_Ico.mp (hmChoice_spec n).1).1
      exact (hC₂ w).trans ((Nat.mul_le_mul_left C hw.2).trans hm_ge)
    refine ⟨φ, hcomp, hinj.mono hball, fun w hwcl hwlen ↦ ?_⟩
    have hw₁ := hball ⟨hwcl, hwlen⟩
    have hφ_bd := (hbd w hw₁.1 hw₁.2).2
    refine ⟨hgen₂ ▸ Subgroup.mem_top _, ?_⟩
    dsimp only [f₂]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn)]
    calc
      (wordLength S₂ (φ w) : ℝ) ≤ ((C * wordLength S₁ (φ w) : ℕ) : ℝ) := by
        exact_mod_cast hC₁ (φ w)
      _ = (C : ℝ) * (wordLength S₁ (φ w) : ℝ) := by push_cast; ring
      _ ≤ (C : ℝ) * f₁ (mChoice n) := mul_le_mul_of_nonneg_left hφ_bd (by positivity)

/-- When $S \subseteq G$ is a finite generating set of $G$, `PaperLib.Group.IsSelfless G` is
equivalent to `PaperLib.Group.IsSelflessWith S`. -/
theorem IsSelfless.iff_isSelflessWith {G : Type*} [_root_.Group G] {S : Set G}
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    IsSelfless G ↔ IsSelflessWith S :=
  ⟨fun ⟨_, hS₁, hgen₁, h⟩ ↦ IsSelflessWith.of_finite_closure hS₁ hgen₁ hS hgen h,
    fun h ↦ ⟨S, hS, hgen, h⟩⟩

end GeneratingSetIndependence

section IsomorphismInvariance

private lemma wordLength_image_mulEquiv_le {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (A : Set G) (g : G) :
    wordLength (e '' A) (e g) ≤ wordLength A g := by
  by_cases hg : g ∈ Subgroup.closure A
  · have hg' : g ∈ Submonoid.closure (symmUnit A) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg'
    have hw' : Monoid.IsWordOver (symmUnit (e '' A)) (w.map e) (e g) := by
      refine ⟨fun b hb ↦ ?_, by rw [← map_list_prod e w, hw.2]⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rcases mem_symmUnit_iff.mp (hw.1 a ha) with haA | hainv | rfl
      · exact mem_symmUnit_iff.mpr (Or.inl ⟨a, haA, rfl⟩)
      · exact mem_symmUnit_iff.mpr (Or.inr (Or.inl ⟨a⁻¹, hainv, map_inv e a⟩))
      · simp
    exact (Monoid.setWordLength_le_length hw').trans_eq (by simp [hlen, wordLength_def])
  · have heg : e g ∉ Subgroup.closure (e '' A) := by
      intro hmem
      apply hg
      have hmap : Subgroup.closure A = (Subgroup.closure (e '' A)).comap e.toMonoidHom := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro a ha
          exact Subgroup.subset_closure ⟨a, ha, rfl⟩
        · intro y hy
          change e y ∈ Subgroup.closure (e '' A) at hy
          rw [← e.symm_apply_apply y]
          have hsymm : ∀ z ∈ Subgroup.closure (e '' A), e.symm z ∈ Subgroup.closure A := by
            intro z hz
            induction hz using Subgroup.closure_induction with
            | mem u hu =>
              obtain ⟨a, ha, rfl⟩ := hu
              simpa using Subgroup.subset_closure ha
            | one => rw [map_one]; exact Subgroup.one_mem _
            | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
            | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
          exact hsymm (e y) hy
      rw [hmap]
      exact hmem
    have heg' : e g ∉ Submonoid.closure (symmUnit (e '' A)) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    rw [wordLength_def, Monoid.setWordLength_eq_zero_of_notMem_closure heg']
    exact Nat.zero_le _

private lemma wordLength_image_mulEquiv {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (A : Set G) (g : G) :
    wordLength (e '' A) (e g) = wordLength A g := by
  refine le_antisymm (wordLength_image_mulEquiv_le e A g) ?_
  have hsymm_img : e.symm '' (e '' A) = A := by
    ext a
    simp
  have h2 := wordLength_image_mulEquiv_le e.symm (e '' A) (e g)
  simpa only [hsymm_img, _root_.MulEquiv.symm_apply_apply] using h2

private lemma mem_closure_image_mulEquiv_iff {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (A : Set G) (g : G) :
    e g ∈ Subgroup.closure (e '' A) ↔ g ∈ Subgroup.closure A := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hsymm : ∀ y ∈ Subgroup.closure (e '' A), e.symm y ∈ Subgroup.closure A := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨a, ha, rfl⟩ := hu
        simpa using Subgroup.subset_closure ha
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    simpa using hsymm (e g) hg
  · induction hg using Subgroup.closure_induction with
    | mem a ha => exact Subgroup.subset_closure ⟨a, ha, rfl⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

private lemma isSelflessWith_image_mulEquiv {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (S : Set G) (h : IsSelflessWith S) :
    IsSelflessWith (e '' S) := by
  let E : G ∗ Multiplicative ℤ ≃* H ∗ Multiplicative ℤ := e.coprodCongr (.refl _)
  have hE_img : E '' mifAlphabet S = mifAlphabet (e '' S) := by
    ext w
    simp only [Set.mem_image, mem_mifAlphabet_iff, E]
    constructor
    · rintro ⟨u, rfl | ⟨s, hs, rfl⟩, rfl⟩
      · left; simp [mixedIdentityGen_def]
      · right; exact ⟨e s, ⟨s, hs, rfl⟩, by simp⟩
    · rintro (rfl | ⟨t, ⟨s, hs, rfl⟩, rfl⟩)
      · exact ⟨mixedIdentityGen, Or.inl rfl, by simp [mixedIdentityGen_def]⟩
      · exact ⟨Monoid.Coprod.inl s, Or.inr ⟨s, hs, rfl⟩, by simp⟩
  obtain ⟨f, hlim, hφ⟩ := h
  refine ⟨f, hlim, fun n ↦ ?_⟩
  obtain ⟨φ, hcomp, hinj, hbd⟩ := hφ n
  let ψ : H ∗ Multiplicative ℤ →* H := e.toMonoidHom.comp (φ.comp E.symm.toMonoidHom)
  refine ⟨ψ, ?_, ?_, fun w hwcl hwlen ↦ ?_⟩
  · ext x
    have hE_symm : E.symm (Monoid.Coprod.inl x) = Monoid.Coprod.inl (e.symm x) := by
      apply E.injective
      simp [E]
    have hc := DFunLike.congr_fun hcomp (e.symm x)
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hc
    simp [ψ, hE_symm, hc]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hpre : ∀ {w : H ∗ Multiplicative ℤ},
        w ∈ Subgroup.closure (mifAlphabet (e '' S)) ∧ wordLength (mifAlphabet (e '' S)) w ≤ n →
        E.symm w ∈ Subgroup.closure (mifAlphabet S) ∧
          wordLength (mifAlphabet S) (E.symm w) ≤ n := by
      intro w hw
      have hcl : E.symm w ∈ Subgroup.closure (mifAlphabet S) := by
        rw [← mem_closure_image_mulEquiv_iff E (mifAlphabet S) (E.symm w), hE_img,
          _root_.MulEquiv.apply_symm_apply]
        exact hw.1
      have hlen : wordLength (mifAlphabet S) (E.symm w) ≤ n := by
        rw [← wordLength_image_mulEquiv E (mifAlphabet S) (E.symm w), hE_img,
          _root_.MulEquiv.apply_symm_apply]
        exact hw.2
      exact ⟨hcl, hlen⟩
    have heq' : φ (E.symm w₁) = φ (E.symm w₂) := e.injective heq
    exact E.symm.injective (hinj (hpre hw₁) (hpre hw₂) heq')
  · have hcl : E.symm w ∈ Subgroup.closure (mifAlphabet S) := by
      rw [← mem_closure_image_mulEquiv_iff E (mifAlphabet S) (E.symm w), hE_img,
        _root_.MulEquiv.apply_symm_apply]
      exact hwcl
    have hlen : wordLength (mifAlphabet S) (E.symm w) ≤ n := by
      rw [← wordLength_image_mulEquiv E (mifAlphabet S) (E.symm w), hE_img,
        _root_.MulEquiv.apply_symm_apply]
      exact hwlen
    obtain ⟨hφ_cl, hφ_bd⟩ := hbd (E.symm w) hcl hlen
    refine ⟨?_, ?_⟩
    · change e (φ (E.symm w)) ∈ Subgroup.closure (e '' S)
      rwa [mem_closure_image_mulEquiv_iff]
    · change (wordLength (e '' S) (e (φ (E.symm w))) : ℝ) ≤ f n
      rw [wordLength_image_mulEquiv]
      exact hφ_bd

end IsomorphismInvariance

private lemma isSelfless_of_mulEquiv {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (h : IsSelfless G) : IsSelfless H := by
  obtain ⟨S, hS, hgen, hself⟩ := h
  refine ⟨e '' S, hS.image e, ?_, isSelflessWith_image_mulEquiv e S hself⟩
  rw [eq_top_iff]
  intro y _
  rw [← e.apply_symm_apply y, mem_closure_image_mulEquiv_iff, hgen]
  exact Subgroup.mem_top _

end Group

namespace MulEquiv

open _root_.PaperLib.Group

/-- Being selfless is invariant under group isomorphism. -/
theorem isSelfless_iff {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    IsSelfless G ↔ IsSelfless H :=
  ⟨isSelfless_of_mulEquiv e, isSelfless_of_mulEquiv e.symm⟩

end MulEquiv

namespace Group

open _root_.Group

section MIFAndBradfordSisto

private lemma eq_mixedIdentityEvalHom {G : Type*} [_root_.Group G]
    (φ : G ∗ Multiplicative ℤ →* G)
    (hcomp : φ.comp Monoid.Coprod.inl = MonoidHom.id G) :
    φ = mixedIdentityEvalHom (φ mixedIdentityGen) := by
  apply Monoid.Coprod.hom_ext
  · simpa [mixedIdentityEvalHom_def] using hcomp
  · apply MonoidHom.ext_mint
    simp [mixedIdentityGen_def]

/-- Every selfless group is mixed-identity-free. -/
theorem IsSelfless.isMixedIdentityFree {G : Type*} [_root_.Group G] (h : IsSelfless G) :
    IsMixedIdentityFree G := by
  obtain ⟨S, _, hgen, f, _, hφ⟩ := h
  rw [isMixedIdentityFree_iff_forall_ne_one]
  intro w hw
  let n : ℕ := wordLength (mifAlphabet S) w
  obtain ⟨φ, hcomp, hinj, _⟩ := hφ n
  have hcl : w ∈ Subgroup.closure (mifAlphabet S) :=
    (closure_mifAlphabet_eq_top hgen) ▸ Subgroup.mem_top w
  have h1_cl : (1 : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S) := Subgroup.one_mem _
  have h1_len : wordLength (mifAlphabet S) (1 : G ∗ Multiplicative ℤ) ≤ n := by simp
  have hne : φ w ≠ 1 := by
    rw [← map_one φ]
    exact fun heq ↦ hw (hinj ⟨hcl, le_rfl⟩ ⟨h1_cl, h1_len⟩ heq)
  refine ⟨φ mixedIdentityGen, ?_⟩
  rw [mixedIdentityEval_def, ← eq_mixedIdentityEvalHom φ hcomp]
  exact hne

/-- Bradford–Sisto (Remark 3.2(i)): if $G$ is selfless with respect to a finite generating set $S$,
then there exists $f : \mathbb{N} \to \mathbb{R}$ with $\liminf_{n \to \infty} f(n)^{1/n} = 1$
bounding `PaperLib.Group.mifGrowth S n` from above for every $n \in \mathbb{N}$. -/
theorem IsSelflessWith.exists_mifGrowth_le {G : Type*} [_root_.Group G] {S : Set G}
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) (hs : IsSelflessWith S) :
    ∃ f : ℕ → ℝ,
      Filter.liminf (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) Filter.atTop = 1 ∧
      ∀ n : ℕ, (mifGrowth S n : ℝ) ≤ f n := by
  obtain ⟨f, hlim, hφ⟩ := hs
  refine ⟨f, hlim, fun n ↦ ?_⟩
  by_cases hne : (mifGrowthSet S n).Nonempty
  · have hmem : mifGrowth S n ∈ mifGrowthSet S n := by
      rw [mifGrowth_def]
      exact Nat.sSup_mem hne (bddAbove_mifGrowthSet hS n)
    obtain ⟨w, hw, hwcl, hwlen, heq⟩ := hmem
    have hn_pos : 1 ≤ n := by
      by_contra! hlt
      have hn0 : n = 0 := Nat.lt_one_iff.mp hlt
      rw [hn0] at hwlen
      exact hw ((wordLength_eq_zero_iff hwcl).mp (Nat.eq_zero_of_le_zero hwlen))
    obtain ⟨φ, hcomp, hinj, hbd⟩ := hφ n
    have h1_cl : (1 : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S) := Subgroup.one_mem _
    have h1_len : wordLength (mifAlphabet S) (1 : G ∗ Multiplicative ℤ) ≤ n := by simp
    have hne_eval : mixedIdentityEval w (φ mixedIdentityGen) ≠ 1 := by
      rw [mixedIdentityEval_def, ← eq_mixedIdentityEvalHom φ hcomp, ← map_one φ]
      exact fun h1 ↦ hw (hinj ⟨hwcl, hwlen⟩ ⟨h1_cl, h1_len⟩ h1)
    have hgen_mem : (mixedIdentityGen : G ∗ Multiplicative ℤ) ∈ mifAlphabet S :=
      mem_mifAlphabet_iff.mpr (Or.inl rfl)
    have hgen_cl : (mixedIdentityGen : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S) :=
      Subgroup.subset_closure hgen_mem
    have hgen_len : wordLength (mifAlphabet S) (mixedIdentityGen : G ∗ Multiplicative ℤ) ≤ n :=
      (wordLength_le_one_of_mem hgen_mem).trans hn_pos
    obtain ⟨hφ_cl, hφ_bd⟩ := hbd mixedIdentityGen hgen_cl hgen_len
    have hcomp_le : mixedIdentityComplexity S w ≤ wordLength S (φ mixedIdentityGen) :=
      mixedIdentityComplexity_le_of_eval_ne_one (hgen ▸ Subgroup.mem_top _) hne_eval
    rw [← heq]
    exact (by exact_mod_cast hcomp_le : (mixedIdentityComplexity S w : ℝ) ≤ _).trans hφ_bd
  · rw [mifGrowth_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero,
      Nat.cast_zero]
    obtain ⟨φ, _, _, hbd⟩ := hφ n
    have h1_cl : (1 : G ∗ Multiplicative ℤ) ∈ Subgroup.closure (mifAlphabet S) := Subgroup.one_mem _
    have h1_len : wordLength (mifAlphabet S) (1 : G ∗ Multiplicative ℤ) ≤ n := by simp
    have h0 := (hbd 1 h1_cl h1_len).2
    simp only [map_one, wordLength_one, Nat.cast_zero] at h0
    exact h0

/-- Bradford–Sisto exponential MIF-growth obstruction: if a group $G$ with finite generating set
$S$ satisfies $c^n \le \mathrm{MIF}_S(n)$ eventually for some $c > 1$, then $G$ is not selfless. -/
theorem IsSelfless.not_of_eventually_exp_le_mifGrowth {G : Type*} [_root_.Group G] {S : Set G}
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {c : ℝ} (hc : 1 < c)
    (hgrow : ∀ᶠ n in Filter.atTop, c ^ n ≤ (mifGrowth S n : ℝ)) :
    ¬ IsSelfless G := by
  intro hself
  rw [IsSelfless.iff_isSelflessWith hS hgen] at hself
  obtain ⟨f, hlim, hle⟩ := hself.exists_mifGrowth_le hS hgen
  have hc_ev : ∀ᶠ n : ℕ in Filter.atTop, c ≤ (f n) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [hgrow, Filter.eventually_ge_atTop 1] with n hn_grow hn1
    have hcn : c ^ n ≤ f n := hn_grow.trans (hle n)
    have hc0 : 0 ≤ c := by linarith
    have hpow_eq : (c ^ n) ^ ((n : ℝ)⁻¹) = c := by
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc0,
        mul_inv_cancel₀ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn1)), Real.rpow_one]
    calc
      c = (c ^ n) ^ ((n : ℝ)⁻¹) := hpow_eq.symm
      _ ≤ (f n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hc0 n) hcn (by positivity)
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) :=
    isCoboundedUnder_ge_of_liminf_eq_one hlim
  have hle_lim := Filter.le_liminf_of_le hcobdd hc_ev
  linarith

end MIFAndBradfordSisto

section Witnesses

/-- Negative witness: no trivial group is selfless. -/
theorem not_isSelfless_of_subsingleton {G : Type*} [_root_.Group G] [Subsingleton G] :
    ¬ IsSelfless G := fun h ↦
  not_isMixedIdentityFree_of_subsingleton h.isMixedIdentityFree

/-- Negative witness: no nontrivial abelian group is selfless. -/
theorem not_isSelfless_of_abelian {G : Type*} [_root_.Group G] [IsMulCommutative G] [Nontrivial G] :
    ¬ IsSelfless G := fun h ↦
  not_isMixedIdentityFree_of_abelian h.isMixedIdentityFree

/-- Concrete negative witness: `Multiplicative ℤ` is not selfless. -/
theorem not_isSelfless_int : ¬ IsSelfless (Multiplicative ℤ) :=
  not_isSelfless_of_abelian

private def coprodFreeGroupEquiv {α : Type*} :
    FreeGroup α ∗ Multiplicative ℤ ≃* FreeGroup (Option α) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (FreeGroup.map Option.some) (zpowersHom _ (FreeGroup.of none)))
    (FreeGroup.lift (fun x ↦ x.elim mixedIdentityGen (Monoid.Coprod.inl ∘ FreeGroup.of)))
    (Monoid.Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a ↦ by simp)
      (MonoidHom.ext_mint (by simp [mixedIdentityGen_def])))
    (FreeGroup.ext_hom _ _ fun x ↦ by
      cases x with
      | none => simp [mixedIdentityGen_def]
      | some a => simp)

private lemma lift_option_coprodFreeGroupEquiv {α : Type*} (w : FreeGroup α ∗ Multiplicative ℤ)
    (g : FreeGroup α) :
    FreeGroup.lift (fun x ↦ x.elim g FreeGroup.of) (coprodFreeGroupEquiv w) =
      mixedIdentityEval w g := by
  have h : (FreeGroup.lift (fun x ↦ x.elim g FreeGroup.of)).comp
      coprodFreeGroupEquiv.toMonoidHom = mixedIdentityEvalHom g :=
    Monoid.Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a ↦ by simp [coprodFreeGroupEquiv])
      (MonoidHom.ext_mint (by simp [coprodFreeGroupEquiv]))
  exact DFunLike.congr_fun h w

private def syllableWord {X : Type*} (s : List (X × ℤ)) : List (X × Bool) :=
  s.flatMap fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2))

private lemma mk_syllableWord {X : Type*} (s : List (X × ℤ)) :
    FreeGroup.mk (syllableWord s) = FreeGroup.syllableProd s := by
  classical
  induction s with
  | nil => simp [syllableWord, ← FreeGroup.one_eq_mk]
  | cons p s ih =>
    simp only [syllableWord, List.flatMap_cons, ← FreeGroup.mul_mk, FreeGroup.syllableProd_cons]
    rw [← ih, ← FreeGroup.toWord_of_zpow p.1 p.2, FreeGroup.mk_toWord]
    rfl

private lemma length_syllableWord {X : Type*} (s : List (X × ℤ)) :
    (syllableWord s).length = (s.map fun p ↦ p.2.natAbs).sum := by
  simp [syllableWord]

private lemma isReduced_syllableWord {X : Type*} :
    ∀ {s : List (X × ℤ)}, FreeGroup.IsSyllableNormal s → FreeGroup.IsReduced (syllableWord s)
  | [], _ => .nil
  | [(x, e)], _ => by
    simp only [syllableWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.isChain_replicate_of_rel _ (fun _ ↦ rfl)
  | (x, e) :: (y, f) :: s, hs => by
    rw [FreeGroup.isSyllableNormal_iff] at hs
    have hs' : FreeGroup.IsSyllableNormal ((y, f) :: s) :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun a ha ↦ hs.1 a (.tail _ ha), hs.2.tail⟩
    have ih := isReduced_syllableWord hs'
    rw [syllableWord, List.flatMap_cons]
    refine List.IsChain.append (List.isChain_replicate_of_rel _ (fun _ ↦ rfl)) ih ?_
    intro a ha b hb hxy
    have ha1 : a = (x, decide (0 ≤ e)) :=
      List.eq_of_mem_replicate (List.mem_of_mem_getLast? ha)
    have hne : f.natAbs ≠ 0 := Int.natAbs_eq_zero.not.mpr (hs.1 (y, f) (by simp))
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (by simp [hne]),
      List.head?_replicate] at hb
    simp only [hne, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
    rw [ha1, ← hb] at hxy
    exact absurd hxy (List.isChain_cons_cons.mp hs.2).1

private lemma syllableProd_ne_one_of_isSyllableNormal {X : Type*} {s : List (X × ℤ)}
    (hs : FreeGroup.IsSyllableNormal s) (hne : s ≠ []) : FreeGroup.syllableProd s ≠ 1 := by
  classical
  have hred := (isReduced_syllableWord hs).reduce_eq
  rw [FreeGroup.isSyllableNormal_iff] at hs
  have hne' : syllableWord s ≠ [] := by
    cases s with
    | nil => exact absurd rfl hne
    | cons p s =>
      simp only [syllableWord, List.flatMap_cons, ne_eq, List.append_eq_nil_iff,
        List.replicate_eq_nil_iff]
      intro h
      exact hs.1 p List.mem_cons_self (Int.natAbs_eq_zero.mp h.1)
  intro h1
  rw [← FreeGroup.toWord_mk, mk_syllableWord, h1, FreeGroup.toWord_one] at hred
  exact hne' hred.symm

private lemma sum_natAbs_le_wordLength_of_isSyllableNormal {X : Type*} {s : List (X × ℤ)}
    (hs : FreeGroup.IsSyllableNormal s) :
    (s.map fun p ↦ p.2.natAbs).sum ≤ FreeGroup.wordLength (FreeGroup.syllableProd s) := by
  classical
  have hred := (isReduced_syllableWord hs).reduce_eq
  rw [← FreeGroup.toWord_mk, mk_syllableWord] at hred
  rw [FreeGroup.wordLength_def, hred, length_syllableWord]

private def appendToNoneTail (sgn : ℤ) :
    ℕ → ℤ → List (Fin 2 × ℤ) → List (Fin 2 × ℤ)
  | 0, z, t' => (0, sgn + z) :: t'
  | k + 1, z, t' => (0, 2 * sgn) :: (1, sgn) :: appendToNoneTail sgn k z t'

private def noneSyms (sgn : ℤ) : ℕ → List (Fin 2 × ℤ)
  | 0 => [(0, sgn), (1, sgn), (0, sgn)]
  | k + 1 => (0, sgn) :: (1, sgn) :: appendToNoneTail sgn k sgn [(1, sgn), (0, sgn)]

private lemma appendToNoneTail_eq_noneSyms_tail (sgn : ℤ) (k : ℕ) (z : ℤ)
    (t' : List (Fin 2 × ℤ)) :
    FreeGroup.syllableProd ((0, sgn) :: (1, sgn) :: appendToNoneTail sgn k z t') =
      (FreeGroup.of (0 : Fin 2) ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^
        (k + 1 : ℕ) * (FreeGroup.of 0 ^ z * FreeGroup.syllableProd t') := by
  induction k with
  | zero =>
    simp [appendToNoneTail, zpow_add, mul_assoc]
  | succ k ih =>
    have ih' : FreeGroup.of (0 : Fin 2) ^ sgn * (FreeGroup.of 1 ^ sgn *
        FreeGroup.syllableProd (appendToNoneTail sgn k z t')) =
        (FreeGroup.of (0 : Fin 2) ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^
          (k + 1 : ℕ) * (FreeGroup.of 0 ^ z * FreeGroup.syllableProd t') := by
      simpa [FreeGroup.syllableProd_cons, mul_assoc] using ih
    calc
      FreeGroup.syllableProd ((0, sgn) :: (1, sgn) :: appendToNoneTail sgn (k + 1) z t')
          = FreeGroup.of 0 ^ sgn * (FreeGroup.of 1 ^ sgn * (FreeGroup.of 0 ^ (2 * sgn) *
              (FreeGroup.of 1 ^ sgn * FreeGroup.syllableProd (appendToNoneTail sgn k z t')))) := by
            simp only [appendToNoneTail, FreeGroup.syllableProd_cons]
      _ = (FreeGroup.of 0 ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) *
            (FreeGroup.of 0 ^ sgn * (FreeGroup.of 1 ^ sgn *
              FreeGroup.syllableProd (appendToNoneTail sgn k z t'))) := by
            rw [two_mul, zpow_add]
            simp only [mul_assoc]
      _ = (FreeGroup.of 0 ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) *
            ((FreeGroup.of 0 ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^ (k + 1 : ℕ) *
              (FreeGroup.of 0 ^ z * FreeGroup.syllableProd t')) := by
            rw [ih']
      _ = (FreeGroup.of 0 ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^ (k + 2 : ℕ) *
            (FreeGroup.of 0 ^ z * FreeGroup.syllableProd t') := by
            rw [← mul_assoc, ← pow_succ']

private lemma appendToNoneTail_normal (sgn : ℤ) (hsgn : sgn ≠ 0) :
    ∀ (k : ℕ) (z : ℤ) (t' : List (Fin 2 × ℤ)),
      sgn + z ≠ 0 →
      (∀ p ∈ t', p.2 ≠ 0) →
      t'.IsChain (fun a b ↦ a.1 ≠ b.1) →
      (∀ p, t'.head? = some p → p.1 ≠ 0) →
      FreeGroup.IsSyllableNormal ((0, sgn) :: (1, sgn) :: appendToNoneTail sgn k z t')
  | 0, z, t', hsz, ht_ne, ht_ch, ht_hd => by
    rw [FreeGroup.isSyllableNormal_iff]
    refine ⟨?_, ?_⟩
    · simp only [appendToNoneTail, List.mem_cons, forall_eq_or_imp]
      exact ⟨hsgn, hsgn, hsz, ht_ne⟩
    · simp only [appendToNoneTail]
      refine List.IsChain.cons_cons Fin.zero_ne_one (List.IsChain.cons_cons Fin.zero_ne_one.symm ?_)
      cases t' with
      | nil => exact .singleton _
      | cons p t'' =>
        exact List.IsChain.cons_cons (Ne.symm (ht_hd p rfl)) ht_ch
  | k + 1, z, t', hsz, ht_ne, ht_ch, ht_hd => by
    have ih := appendToNoneTail_normal sgn hsgn k z t' hsz ht_ne ht_ch ht_hd
    rw [FreeGroup.isSyllableNormal_iff] at ih ⊢
    refine ⟨?_, ?_⟩
    · simp only [appendToNoneTail, List.mem_cons, forall_eq_or_imp]
      have h2 : 2 * sgn ≠ 0 := mul_ne_zero two_ne_zero hsgn
      have ih1 : sgn ≠ 0 ∧ sgn ≠ 0 ∧ ∀ a ∈ appendToNoneTail sgn k z t', a.2 ≠ 0 := by
        simpa [List.mem_cons] using ih.1
      exact ⟨hsgn, hsgn, h2, hsgn, ih1.2.2⟩
    · simp only [appendToNoneTail]
      refine List.IsChain.cons_cons Fin.zero_ne_one (List.IsChain.cons_cons Fin.zero_ne_one.symm
        (List.IsChain.cons_cons Fin.zero_ne_one ih.2.tail))

private lemma noneSyms_normal_and_prod (sgn : ℤ) (hsgn : sgn ≠ 0) (k : ℕ) :
    FreeGroup.IsSyllableNormal (noneSyms sgn k) ∧
    FreeGroup.syllableProd (noneSyms sgn k) =
      (FreeGroup.of (0 : Fin 2) ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^
        (k + 1 : ℕ) := by
  cases k with
  | zero =>
    refine ⟨FreeGroup.isSyllableNormal_iff.mpr ⟨by simp [noneSyms, hsgn], ?_⟩, ?_⟩
    · exact List.IsChain.cons_cons Fin.zero_ne_one
        (List.IsChain.cons_cons Fin.zero_ne_one.symm (.singleton _))
    · simp [noneSyms, mul_assoc]
  | succ k =>
    refine ⟨?_, ?_⟩
    · simp only [noneSyms]
      refine appendToNoneTail_normal sgn hsgn k sgn [(1, sgn), (0, sgn)]
        (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hsgn)
        (by simp [hsgn])
        (List.IsChain.cons_cons Fin.zero_ne_one.symm (.singleton _))
        (by
          intro p hp
          simp only [List.head?_cons, Option.some.injEq] at hp
          rw [← hp]
          exact Fin.zero_ne_one.symm)
    · have heq := appendToNoneTail_eq_noneSyms_tail sgn k sgn [(1, sgn), (0, sgn)]
      simp only [noneSyms]
      rw [heq]
      simp only [FreeGroup.syllableProd_cons, FreeGroup.syllableProd_nil, mul_one]
      have h1 : FreeGroup.of (0 : Fin 2) ^ sgn * (FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) =
          FreeGroup.of 0 ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn := by
        group
      rw [h1, ← pow_succ]

private lemma noneSyms_append_normal_and_prod (sgn : ℤ) (hsgn : sgn ≠ 0) (k : ℕ)
    (t' : List (Fin 2 × ℤ)) (ht'_ne : ∀ p ∈ t', p.2 ≠ 0)
    (ht'_ch : t'.IsChain (fun a b ↦ a.1 ≠ b.1))
    (ht'_hd : ∀ p, t'.head? = some p → p.1 = 1) :
    ∃ t : List (Fin 2 × ℤ),
      FreeGroup.IsSyllableNormal t ∧
      (∃ t₀, t = (0, sgn) :: t₀) ∧
      FreeGroup.syllableProd t =
        (FreeGroup.of (0 : Fin 2) ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^
          (k + 1 : ℕ) * FreeGroup.syllableProd t' := by
  cases k with
  | zero =>
    refine ⟨(0, sgn) :: (1, sgn) :: (0, sgn) :: t', ?_, ⟨_, rfl⟩, by simp [mul_assoc]⟩
    rw [FreeGroup.isSyllableNormal_iff]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hsgn, hsgn, hsgn, ht'_ne⟩
    · refine List.IsChain.cons_cons Fin.zero_ne_one
        (List.IsChain.cons_cons Fin.zero_ne_one.symm ?_)
      cases t' with
      | nil => exact .singleton _
      | cons p t'' =>
        exact List.IsChain.cons_cons (by rw [ht'_hd p rfl]; exact Fin.zero_ne_one) ht'_ch
  | succ k =>
    refine ⟨(0, sgn) :: (1, sgn) :: appendToNoneTail sgn k sgn ((1, sgn) :: (0, sgn) :: t'),
      ?_, ⟨_, rfl⟩, ?_⟩
    · refine appendToNoneTail_normal sgn hsgn k sgn ((1, sgn) :: (0, sgn) :: t')
        (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hsgn)
        ?_ ?_ (by
          intro p hp
          simp only [List.head?_cons, Option.some.injEq] at hp
          rw [← hp]
          exact Fin.zero_ne_one.symm)
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hsgn, hsgn, ht'_ne⟩
      · refine List.IsChain.cons_cons Fin.zero_ne_one.symm ?_
        cases t' with
        | nil => exact .singleton _
        | cons p t'' =>
          exact List.IsChain.cons_cons (by rw [ht'_hd p rfl]; exact Fin.zero_ne_one) ht'_ch
    · have heq := appendToNoneTail_eq_noneSyms_tail sgn k sgn ((1, sgn) :: (0, sgn) :: t')
      rw [heq]
      simp only [FreeGroup.syllableProd_cons]
      have h1 : FreeGroup.of (0 : Fin 2) ^ sgn * (FreeGroup.of 1 ^ sgn *
          (FreeGroup.of 0 ^ sgn * FreeGroup.syllableProd t')) =
          (FreeGroup.of 0 ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) *
            FreeGroup.syllableProd t' := by group
      rw [h1, ← mul_assoc, ← pow_succ]

private lemma noneBlock_zpow_eq (m : ℤ) (e : ℤ) (he : e ≠ 0) :
    (FreeGroup.of (0 : Fin 2) ^ m * FreeGroup.of 1 ^ m * FreeGroup.of 0 ^ m) ^ e =
      (FreeGroup.of (0 : Fin 2) ^ (e.sign * m) * FreeGroup.of 1 ^ (e.sign * m) *
        FreeGroup.of 0 ^ (e.sign * m)) ^ ((e.natAbs - 1) + 1 : ℕ) := by
  have hk : (e.natAbs - 1) + 1 = e.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.mpr he)
  rw [hk]
  rcases Int.lt_trichotomy e 0 with he_neg | rfl | he_pos
  · rw [Int.sign_eq_neg_one_of_neg he_neg, neg_one_mul]
    have hexp : e = -(e.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos he_neg.le
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    congr 1
    group
  · exact absurd rfl he
  · rw [Int.sign_eq_one_of_pos he_pos, one_mul]
    have hexp : e = (e.natAbs : ℤ) := (Int.natAbs_of_nonneg he_pos.le).symm
    rw [hexp, zpow_natCast]
    simp only [Int.natAbs_natCast]

private lemma eval_syllableProd_normal_of_small {m : ℤ} (hm : 0 < m)
    (s : List (Option (Fin 2) × ℤ)) (hs : FreeGroup.IsSyllableNormal s)
    (hsmall : ∀ p ∈ s, (p.2.natAbs : ℤ) < m) :
    ∃ t : List (Fin 2 × ℤ),
      FreeGroup.IsSyllableNormal t ∧
      FreeGroup.syllableProd t =
        FreeGroup.lift (fun x ↦ x.elim
          (FreeGroup.of (0 : Fin 2) ^ m * FreeGroup.of 1 ^ m * FreeGroup.of 0 ^ m)
          FreeGroup.of) (FreeGroup.syllableProd s) ∧
      (s = [] → t = []) ∧
      (∀ d s', s = (some 1, d) :: s' → ∃ t', t = (1, d) :: t') ∧
      (∀ e s', s = (none, e) :: s' → ∃ t', t = (0, e.sign * m) :: t') ∧
      (∀ c s', s = (some 0, c) :: s' →
        (∃ t', t = (0, c) :: t') ∨
        (∃ e₀ s'', s' = (none, e₀) :: s'' ∧ ∃ t', t = (0, c + e₀.sign * m) :: t')) := by
  induction s with
  | nil =>
    exact ⟨[], FreeGroup.isSyllableNormal_iff.mpr ⟨by simp, .nil⟩, by simp, fun _ ↦ rfl,
      by simp, by simp, by simp⟩
  | cons p s' ih =>
    rw [FreeGroup.isSyllableNormal_iff] at hs
    have hs' : FreeGroup.IsSyllableNormal s' :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun q hq ↦ hs.1 q (.tail _ hq), hs.2.tail⟩
    have hsmall' : ∀ q ∈ s', (q.2.natAbs : ℤ) < m := fun q hq ↦ hsmall q (.tail _ hq)
    obtain ⟨t', ht'_norm, ht'_prod, ht'_nil, ht'_one, ht'_none, ht'_zero⟩ := ih hs' hsmall'
    have hp_ne : p.2 ≠ 0 := hs.1 p List.mem_cons_self
    have hp_small : (p.2.natAbs : ℤ) < m := hsmall p List.mem_cons_self
    rcases p with ⟨_ | i, e⟩
    · -- p = (none, e)
      let sgn : ℤ := e.sign * m
      have hsgn_ne : sgn ≠ 0 := by
        rcases Int.lt_trichotomy e 0 with hneg | rfl | hpos
        · simp [sgn, Int.sign_eq_neg_one_of_neg hneg, hm.ne']
        · exact absurd rfl hp_ne
        · simp [sgn, Int.sign_eq_one_of_pos hpos, hm.ne']
      let k : ℕ := e.natAbs - 1
      have hlift : FreeGroup.lift (fun x ↦ x.elim
          (FreeGroup.of (0 : Fin 2) ^ m * FreeGroup.of 1 ^ m * FreeGroup.of 0 ^ m)
          FreeGroup.of) (FreeGroup.syllableProd ((none, e) :: s')) =
          (FreeGroup.of (0 : Fin 2) ^ sgn * FreeGroup.of 1 ^ sgn * FreeGroup.of 0 ^ sgn) ^
            (k + 1 : ℕ) * FreeGroup.syllableProd t' := by
        simp only [FreeGroup.syllableProd_cons, map_mul, map_zpow, FreeGroup.lift_apply_of,
          Option.elim_none, ht'_prod, noneBlock_zpow_eq m e hp_ne]
        rfl
      cases s' with
      | nil =>
        have ht'_eq : t' = [] := ht'_nil rfl
        obtain ⟨hnorm, hprod⟩ := noneSyms_normal_and_prod sgn hsgn_ne k
        refine ⟨noneSyms sgn k, hnorm, ?_, by simp, by simp, ?_, by simp⟩
        · rw [hlift, ht'_eq, FreeGroup.syllableProd_nil, mul_one, hprod]
        · intro e' s'' hcons
          injection hcons with h1 h2
          injection h1 with _ he'
          subst he'
          cases k <;> exact ⟨_, rfl⟩
      | cons q s'' =>
        rcases q with ⟨_ | j, f⟩
        · exact absurd rfl (List.isChain_cons_cons.mp hs.2).1
        by_cases hj : j = 0
        · subst hj
          -- q = (some 0, f)
          have hf_ne : f ≠ 0 :=
            (FreeGroup.isSyllableNormal_iff.mp hs').1 (some 0, f) List.mem_cons_self
          have hf_small : (f.natAbs : ℤ) < m := hsmall' (some 0, f) List.mem_cons_self
          have habs_f : |f| < m := by
            rwa [← Int.natCast_natAbs]
          rcases ht'_zero f s'' rfl with ⟨t'', ht''_eq⟩ | ⟨e₀, s''', hs''_eq, t'', ht''_eq⟩
          · -- t' = (0, f) :: t''
            have ht''_norm : FreeGroup.IsSyllableNormal t'' := by
              rw [ht''_eq] at ht'_norm
              rw [FreeGroup.isSyllableNormal_iff] at ht'_norm ⊢
              exact ⟨fun x hx ↦ ht'_norm.1 x (.tail _ hx), ht'_norm.2.tail⟩
            have ht''_hd : ∀ r, t''.head? = some r → r.1 ≠ 0 := by
              intro r hr
              rw [ht''_eq] at ht'_norm
              rw [FreeGroup.isSyllableNormal_iff] at ht'_norm
              cases t'' with
              | nil => simp at hr
              | cons r₀ t''' =>
                simp only [List.head?_cons, Option.some.injEq] at hr
                rw [← hr]
                exact (List.isChain_cons_cons.mp ht'_norm.2).1.symm
            have hsgn_f : sgn + f ≠ 0 := by
              have hsgn_abs : |sgn| = m := by
                rcases Int.lt_trichotomy e 0 with hneg | rfl | hpos
                · simp [sgn, Int.sign_eq_neg_one_of_neg hneg, abs_of_pos hm]
                · exact absurd rfl hp_ne
                · simp [sgn, Int.sign_eq_one_of_pos hpos, abs_of_pos hm]
              intro h0
              have h1 : |sgn| = |f| := by
                have : sgn = -f := eq_neg_of_add_eq_zero_left h0
                rw [this, abs_neg]
              linarith
            let t := (0, sgn) :: (1, sgn) :: appendToNoneTail sgn k f t''
            refine ⟨t, ?_, ?_, by simp [t], by simp [t], ?_, by simp [t]⟩
            · rw [FreeGroup.isSyllableNormal_iff] at ht''_norm
              exact appendToNoneTail_normal sgn hsgn_ne k f t'' hsgn_f
                ht''_norm.1 ht''_norm.2 ht''_hd
            · rw [hlift, ht''_eq, appendToNoneTail_eq_noneSyms_tail sgn k f t'',
                FreeGroup.syllableProd_cons]
            · intro e' _ hcons
              injection hcons with h1 _
              injection h1 with _ he'
              subst he'
              exact ⟨_, rfl⟩
          · -- s'' = (none, e₀) :: s''', t' = (0, f + e₀.sign * m) :: t''
            have he₀_ne : e₀ ≠ 0 := by
              rw [hs''_eq] at hs'
              rw [FreeGroup.isSyllableNormal_iff] at hs'
              exact hs'.1 (none, e₀) (.tail _ List.mem_cons_self)
            have ht''_norm : FreeGroup.IsSyllableNormal t'' := by
              rw [ht''_eq] at ht'_norm
              rw [FreeGroup.isSyllableNormal_iff] at ht'_norm ⊢
              exact ⟨fun x hx ↦ ht'_norm.1 x (.tail _ hx), ht'_norm.2.tail⟩
            have ht''_hd : ∀ r, t''.head? = some r → r.1 ≠ 0 := by
              intro r hr
              rw [ht''_eq] at ht'_norm
              rw [FreeGroup.isSyllableNormal_iff] at ht'_norm
              cases t'' with
              | nil => simp at hr
              | cons r₀ t''' =>
                simp only [List.head?_cons, Option.some.injEq] at hr
                rw [← hr]
                exact (List.isChain_cons_cons.mp ht'_norm.2).1.symm
            have hsgn_sum : sgn + (f + e₀.sign * m) ≠ 0 := by
              rcases Int.lt_trichotomy e 0 with he_neg | rfl | he_pos <;>
              rcases Int.lt_trichotomy e₀ 0 with he₀_neg | rfl | he₀_pos
              · simp only [sgn, Int.sign_eq_neg_one_of_neg he_neg,
                  Int.sign_eq_neg_one_of_neg he₀_neg, neg_one_mul]
                linarith [abs_lt.mp habs_f]
              · exact absurd rfl he₀_ne
              · simp only [sgn, Int.sign_eq_neg_one_of_neg he_neg,
                  Int.sign_eq_one_of_pos he₀_pos, neg_one_mul, one_mul]
                intro h0
                exact hf_ne (by linarith)
              · exact absurd rfl hp_ne
              · exact absurd rfl hp_ne
              · exact absurd rfl hp_ne
              · simp only [sgn, Int.sign_eq_one_of_pos he_pos,
                  Int.sign_eq_neg_one_of_neg he₀_neg, one_mul, neg_one_mul]
                intro h0
                exact hf_ne (by linarith)
              · exact absurd rfl he₀_ne
              · simp only [sgn, Int.sign_eq_one_of_pos he_pos,
                  Int.sign_eq_one_of_pos he₀_pos, one_mul]
                linarith [abs_lt.mp habs_f]
            let t := (0, sgn) :: (1, sgn) :: appendToNoneTail sgn k (f + e₀.sign * m) t''
            refine ⟨t, ?_, ?_, by simp [t], by simp [t], ?_, by simp [t]⟩
            · rw [FreeGroup.isSyllableNormal_iff] at ht''_norm
              exact appendToNoneTail_normal sgn hsgn_ne k (f + e₀.sign * m) t'' hsgn_sum
                ht''_norm.1 ht''_norm.2 ht''_hd
            · rw [hlift, ht''_eq, appendToNoneTail_eq_noneSyms_tail sgn k (f + e₀.sign * m) t'',
                FreeGroup.syllableProd_cons]
            · intro e' _ hcons
              injection hcons with h1 _
              injection h1 with _ he'
              subst he'
              exact ⟨_, rfl⟩
        · have hj1 : j = 1 := by omega
          subst hj1
          -- q = (some 1, f)
          obtain ⟨t'', ht''_eq⟩ := ht'_one f s'' rfl
          have ht'_hd : ∀ r, t'.head? = some r → r.1 = 1 := by
            intro r hr
            rw [ht''_eq, List.head?_cons, Option.some.injEq] at hr
            rw [← hr]
          rw [FreeGroup.isSyllableNormal_iff] at ht'_norm
          obtain ⟨t, ht_norm, ht_hd, ht_prod⟩ := noneSyms_append_normal_and_prod sgn hsgn_ne k t'
            ht'_norm.1 ht'_norm.2 ht'_hd
          refine ⟨t, ht_norm, hlift ▸ ht_prod, ?_, by simp, ?_, by simp⟩
          · intro h; simp at h
          · intro e' _ hcons
            injection hcons with h1 _
            injection h1 with _ he'
            subst he'
            exact ht_hd
    · by_cases hi : i = 0
      · subst hi
        -- p = (some 0, e)
        have hlift : FreeGroup.lift (fun x ↦ x.elim
            (FreeGroup.of (0 : Fin 2) ^ m * FreeGroup.of 1 ^ m * FreeGroup.of 0 ^ m)
            FreeGroup.of) (FreeGroup.syllableProd ((some 0, e) :: s')) =
            FreeGroup.of (0 : Fin 2) ^ e * FreeGroup.syllableProd t' := by
          simp [FreeGroup.syllableProd_cons, ht'_prod]
        cases s' with
        | nil =>
          have ht'_eq : t' = [] := ht'_nil rfl
          refine ⟨[(0, e)], FreeGroup.isSyllableNormal_iff.mpr ⟨by simp [hp_ne], .singleton _⟩,
            ?_, by simp, by simp, by simp, ?_⟩
          · rw [hlift, ht'_eq, FreeGroup.syllableProd_nil, mul_one, FreeGroup.syllableProd_cons,
              FreeGroup.syllableProd_nil, mul_one]
          · intro c s'' hcons
            injection hcons with h1 _
            injection h1 with _ hc
            subst hc
            exact Or.inl ⟨[], rfl⟩
        | cons q s'' =>
          rcases q with ⟨_ | j, f⟩
          · -- q = (none, f)
            obtain ⟨t'', ht''_eq⟩ := ht'_none f s'' rfl
            have hf_ne : f ≠ 0 :=
              (FreeGroup.isSyllableNormal_iff.mp hs').1 (none, f) List.mem_cons_self
            have habs_e : |e| < m := by
              rwa [← Int.natCast_natAbs]
            have hsum_ne : e + f.sign * m ≠ 0 := by
              rcases Int.lt_trichotomy f 0 with hneg | rfl | hpos
              · simp only [Int.sign_eq_neg_one_of_neg hneg, neg_one_mul]
                linarith [abs_lt.mp habs_e]
              · exact absurd rfl hf_ne
              · simp only [Int.sign_eq_one_of_pos hpos, one_mul]
                linarith [abs_lt.mp habs_e]
            have ht''_norm : FreeGroup.IsSyllableNormal ((0, e + f.sign * m) :: t'') := by
              rw [ht''_eq] at ht'_norm
              rw [FreeGroup.isSyllableNormal_iff] at ht'_norm ⊢
              refine ⟨?_, ?_⟩
              · simp only [List.mem_cons, forall_eq_or_imp]
                exact ⟨hsum_ne, fun x hx ↦ ht'_norm.1 x (.tail _ hx)⟩
              · cases t'' with
                | nil => exact .singleton _
                | cons r t''' =>
                  exact List.IsChain.cons_cons (List.isChain_cons_cons.mp ht'_norm.2).1
                    ht'_norm.2.tail
            refine ⟨(0, e + f.sign * m) :: t'', ht''_norm, ?_, by simp, by simp, by simp, ?_⟩
            · rw [hlift, ht''_eq]
              simp only [FreeGroup.syllableProd_cons, zpow_add, mul_assoc]
            · intro c s''' hcons
              injection hcons with h1 h2
              injection h1 with _ hc
              subst hc h2
              exact Or.inr ⟨f, s'', rfl, t'', rfl⟩
          · by_cases hj : j = 0
            · subst hj
              exact absurd rfl (List.isChain_cons_cons.mp hs.2).1
            · have hj1 : j = 1 := by omega
              subst hj1
              -- q = (some 1, f)
              obtain ⟨t'', ht''_eq⟩ := ht'_one f s'' rfl
              have ht_norm : FreeGroup.IsSyllableNormal ((0, e) :: t') := by
                rw [ht''_eq] at ht'_norm ⊢
                rw [FreeGroup.isSyllableNormal_iff] at ht'_norm ⊢
                exact ⟨List.forall_mem_cons.mpr ⟨hp_ne, ht'_norm.1⟩,
                  List.IsChain.cons_cons Fin.zero_ne_one ht'_norm.2⟩
              refine ⟨(0, e) :: t', ht_norm, ?_, by simp, by simp, by simp, ?_⟩
              · rw [hlift, FreeGroup.syllableProd_cons]
              · intro c _ hcons
                injection hcons with h1 _
                injection h1 with _ hc
                subst hc
                exact Or.inl ⟨t', rfl⟩
      · have hi1 : i = 1 := by omega
        subst hi1
        -- p = (some 1, e)
        have hlift : FreeGroup.lift (fun x ↦ x.elim
            (FreeGroup.of (0 : Fin 2) ^ m * FreeGroup.of 1 ^ m * FreeGroup.of 0 ^ m)
            FreeGroup.of) (FreeGroup.syllableProd ((some 1, e) :: s')) =
            FreeGroup.of (1 : Fin 2) ^ e * FreeGroup.syllableProd t' := by
          simp [FreeGroup.syllableProd_cons, ht'_prod]
        have ht_norm : FreeGroup.IsSyllableNormal ((1, e) :: t') := by
          rw [FreeGroup.isSyllableNormal_iff] at ht'_norm ⊢
          refine ⟨List.forall_mem_cons.mpr ⟨hp_ne, ht'_norm.1⟩, ?_⟩
          cases s' with
          | nil =>
            rw [ht'_nil rfl]
            exact .singleton _
          | cons q s'' =>
            rcases q with ⟨_ | j, f⟩
            · obtain ⟨t'', ht''_eq⟩ := ht'_none f s'' rfl
              rw [ht''_eq] at ht'_norm ⊢
              exact List.IsChain.cons_cons Fin.zero_ne_one.symm ht'_norm.2
            · by_cases hj : j = 0
              · subst hj
                rcases ht'_zero f s'' rfl with ⟨t'', ht''_eq⟩ | ⟨_, _, _, t'', ht''_eq⟩
                · rw [ht''_eq] at ht'_norm ⊢
                  exact List.IsChain.cons_cons Fin.zero_ne_one.symm ht'_norm.2
                · rw [ht''_eq] at ht'_norm ⊢
                  exact List.IsChain.cons_cons Fin.zero_ne_one.symm ht'_norm.2
              · have hj1 : j = 1 := by omega
                subst hj1
                exact absurd rfl (List.isChain_cons_cons.mp hs.2).1
        refine ⟨(1, e) :: t', ht_norm, ?_, by simp, ?_, by simp, by simp⟩
        · rw [hlift, FreeGroup.syllableProd_cons]
        · intro d _ hcons
          injection hcons with h1 _
          injection h1 with _ hd
          subst hd
          exact ⟨t', rfl⟩

/-- Positive witness: the free group `FreeGroup (Fin 2)` of rank $2$ is selfless. -/
theorem isSelfless_freeGroup_fin_two : IsSelfless (FreeGroup (Fin 2)) := by
  let a₀ : FreeGroup (Fin 2) := FreeGroup.of 0
  let a₁ : FreeGroup (Fin 2) := FreeGroup.of 1
  let S : Set (FreeGroup (Fin 2)) := {a₀, a₁}
  have hS_fin : S.Finite := (Set.finite_singleton a₁).insert a₀
  have hgen : Subgroup.closure S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    induction g using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of i =>
      fin_cases i
      · exact Subgroup.subset_closure (by simp [S, a₀])
      · exact Subgroup.subset_closure (by simp [S, a₁])
    | inv_of _ ih => exact Subgroup.inv_mem _ ih
    | mul _ _ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
  refine ⟨S, hS_fin, hgen, ?_⟩
  let f : ℕ → ℝ := fun n ↦ ((6 * n + 6) * n + 1 : ℝ)
  have hlim : Filter.liminf (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) Filter.atTop = 1 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (f n) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
      have hhi : Filter.Tendsto (fun n : ℕ ↦ (13 : ℝ) ^ ((n : ℝ)⁻¹) *
          (((n : ℝ) ^ ((n : ℝ)⁻¹)) ^ (2 : ℕ))) Filter.atTop (nhds (1 * 1 ^ (2 : ℕ))) := by
        have h13 : Filter.Tendsto (fun n : ℕ ↦ (13 : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
          have h := (Real.continuousAt_const_rpow (a := (13 : ℝ)) (b := (0 : ℝ))
            (by norm_num)).tendsto.comp tendsto_inv_atTop_nhds_zero_nat
          simpa only [Function.comp_def, Real.rpow_zero] using h
        have hroot : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
          have h := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
          simpa only [Function.comp_def, one_div] using h
        exact h13.mul (hroot.pow 2)
      rw [one_pow, one_mul] at hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hf_ge : 1 ≤ f n := by
          dsimp only [f]
          nlinarith
        exact Real.one_le_rpow hf_ge (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hf_nonneg : 0 ≤ f n := by dsimp only [f]; positivity
        have hf_le : f n ≤ (13 : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
          dsimp only [f]
          have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        calc
          (f n) ^ ((n : ℝ)⁻¹) ≤ ((13 : ℝ) * (n : ℝ) ^ (2 : ℕ)) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow hf_nonneg hf_le (by positivity)
          _ = (13 : ℝ) ^ ((n : ℝ)⁻¹) * ((n : ℝ) ^ (2 : ℕ)) ^ ((n : ℝ)⁻¹) :=
            Real.mul_rpow (by norm_num) (by positivity)
          _ = (13 : ℝ) ^ ((n : ℝ)⁻¹) * ((n : ℝ) ^ ((n : ℝ)⁻¹)) ^ (2 : ℕ) := by
            congr 1
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le, mul_comm]
    exact htend.liminf_eq
  refine ⟨f, hlim, fun n ↦ ?_⟩
  let m : ℤ := 2 * (n : ℤ) + 2
  let x : FreeGroup (Fin 2) := a₀ ^ m * a₁ ^ m * a₀ ^ m
  let φ : FreeGroup (Fin 2) ∗ Multiplicative ℤ →* FreeGroup (Fin 2) := mixedIdentityEvalHom x
  have hcomp : φ.comp Monoid.Coprod.inl = MonoidHom.id (FreeGroup (Fin 2)) := by
    ext g
    simp [φ]
  have ha₀_len : wordLength S a₀ ≤ 1 := wordLength_le_one_of_mem (by simp [S, a₀])
  have ha₁_len : wordLength S a₁ ≤ 1 := wordLength_le_one_of_mem (by simp [S, a₁])
  have hpow_len : ∀ (g : FreeGroup (Fin 2)) (k : ℕ), wordLength S (g ^ k) ≤ k * wordLength S g := by
    intro g k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (wordLength_mul_le hgen _ _).trans (Nat.add_le_add ih le_rfl)
  have hx_len : wordLength S x ≤ 6 * n + 6 := by
    have hm_eq : m = ((2 * n + 2 : ℕ) : ℤ) := by dsimp only [m]; push_cast; ring
    have hx_eq : x = a₀ ^ (2 * n + 2) * a₁ ^ (2 * n + 2) * a₀ ^ (2 * n + 2) := by
      dsimp only [x]
      simp only [hm_eq, zpow_natCast]
    rw [hx_eq]
    calc
      wordLength S (a₀ ^ (2 * n + 2) * a₁ ^ (2 * n + 2) * a₀ ^ (2 * n + 2))
          ≤ wordLength S (a₀ ^ (2 * n + 2) * a₁ ^ (2 * n + 2)) +
              wordLength S (a₀ ^ (2 * n + 2)) := wordLength_mul_le hgen _ _
      _ ≤ (wordLength S (a₀ ^ (2 * n + 2)) + wordLength S (a₁ ^ (2 * n + 2))) +
            wordLength S (a₀ ^ (2 * n + 2)) :=
          Nat.add_le_add_right (wordLength_mul_le hgen _ _) _
      _ ≤ ((2 * n + 2) * wordLength S a₀ + (2 * n + 2) * wordLength S a₁) +
            (2 * n + 2) * wordLength S a₀ := by
          refine Nat.add_le_add (Nat.add_le_add (hpow_len _ _) (hpow_len _ _)) (hpow_len _ _)
      _ ≤ (2 * n + 2) * 1 + (2 * n + 2) * 1 + (2 * n + 2) * 1 := by
          refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha₀_len)
            (Nat.mul_le_mul_left _ ha₁_len)) (Nat.mul_le_mul_left _ ha₀_len)
      _ = 6 * n + 6 := by ring
  have hword_bd : ∀ w : FreeGroup (Fin 2) ∗ Multiplicative ℤ,
      w ∈ Subgroup.closure (mifAlphabet S) →
      wordLength S (φ w) ≤ (6 * n + 6) * wordLength (mifAlphabet S) w := by
    intro w hwcl
    have hmem := mem_symmUnit_pow_wordLength_of_mem_closure hwcl
    obtain ⟨L, ⟨hL_mem, hL_prod⟩, hL_len⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hmem
    have hgen_prod : ∀ u ∈ L, wordLength S (φ u) ≤ 6 * n + 6 := by
      intro u hu
      have hsingle : ∀ v ∈ mifAlphabet S, wordLength S (φ v) ≤ 6 * n + 6 := by
        intro v hv
        rcases mem_mifAlphabet_iff.mp hv with rfl | ⟨s, hs, rfl⟩
        · simpa [φ] using hx_len
        · have hs_len : wordLength S s ≤ 1 := wordLength_le_one_of_mem hs
          simpa [φ] using hs_len.trans (by omega)
      rcases mem_symmUnit_iff.mp (hL_mem u hu) with hv | hvinv | rfl
      · exact hsingle u hv
      · rw [← wordLength_inv, ← map_inv]
        exact hsingle u⁻¹ hvinv
      · simp
    have hlist_bd : ∀ M : List (FreeGroup (Fin 2) ∗ Multiplicative ℤ),
        (∀ u ∈ M, wordLength S (φ u) ≤ 6 * n + 6) →
        wordLength S (φ M.prod) ≤ (6 * n + 6) * M.length := by
      intro M hM
      induction M with
      | nil => simp
      | cons u M ih =>
        rw [List.prod_cons, map_mul, List.length_cons, Nat.mul_succ, Nat.add_comm]
        exact (wordLength_mul_le hgen _ _).trans (Nat.add_le_add
          (hM u List.mem_cons_self) (ih fun v hv ↦ hM v (.tail _ hv)))
    calc
      wordLength S (φ w) = wordLength S (φ L.prod) := by rw [hL_prod]
      _ ≤ (6 * n + 6) * L.length := hlist_bd L hgen_prod
      _ = (6 * n + 6) * wordLength (mifAlphabet S) w := by rw [hL_len]
  have hcoprod_bd : ∀ w : FreeGroup (Fin 2) ∗ Multiplicative ℤ,
      w ∈ Subgroup.closure (mifAlphabet S) →
      FreeGroup.wordLength (coprodFreeGroupEquiv w) ≤ wordLength (mifAlphabet S) w := by
    intro w hwcl
    have hmem := mem_symmUnit_pow_wordLength_of_mem_closure hwcl
    obtain ⟨L, ⟨hL_mem, hL_prod⟩, hL_len⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hmem
    have hsingle : ∀ v ∈ mifAlphabet S,
        FreeGroup.wordLength (coprodFreeGroupEquiv v) ≤ 1 := by
      intro v hv
      rcases mem_mifAlphabet_iff.mp hv with rfl | ⟨s, hs, rfl⟩
      · have hgen_eq : coprodFreeGroupEquiv (mixedIdentityGen : FreeGroup (Fin 2) ∗
            Multiplicative ℤ) = FreeGroup.of none := by
          simp [coprodFreeGroupEquiv, mixedIdentityGen_def]
        rw [hgen_eq, FreeGroup.wordLength_of]
      · rcases hs with rfl | rfl
        · have hinl : coprodFreeGroupEquiv (Monoid.Coprod.inl a₀) = FreeGroup.of (some 0) := by
            simp [coprodFreeGroupEquiv, a₀]
          rw [hinl, FreeGroup.wordLength_of]
        · have hinl : coprodFreeGroupEquiv (Monoid.Coprod.inl a₁) = FreeGroup.of (some 1) := by
            simp [coprodFreeGroupEquiv, a₁]
          rw [hinl, FreeGroup.wordLength_of]
    have hlist_bd : ∀ M : List (FreeGroup (Fin 2) ∗ Multiplicative ℤ),
        (∀ u ∈ M, u ∈ symmUnit (mifAlphabet S)) →
        FreeGroup.wordLength (coprodFreeGroupEquiv M.prod) ≤ M.length := by
      intro M hM
      induction M with
      | nil => simp [FreeGroup.wordLength_one]
      | cons u M ih =>
        rw [List.prod_cons, map_mul, List.length_cons]
        have hu_le : FreeGroup.wordLength (coprodFreeGroupEquiv u) ≤ 1 := by
          rcases mem_symmUnit_iff.mp (hM u List.mem_cons_self) with hv | hvinv | rfl
          · exact hsingle u hv
          · rw [← FreeGroup.wordLength_inv, ← map_inv]
            exact hsingle u⁻¹ hvinv
          · simp [FreeGroup.wordLength_one]
        exact (FreeGroup.wordLength_mul_le _ _).trans
          ((Nat.add_le_add hu_le (ih fun v hv ↦ hM v (.tail _ hv))).trans_eq (Nat.add_comm 1 _))
    calc
      FreeGroup.wordLength (coprodFreeGroupEquiv w)
          = FreeGroup.wordLength (coprodFreeGroupEquiv L.prod) := by rw [hL_prod]
      _ ≤ L.length := hlist_bd L hL_mem
      _ = wordLength (mifAlphabet S) w := hL_len
  refine ⟨φ, hcomp, ?_, fun w hwcl hwlen ↦ ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    let w : FreeGroup (Fin 2) ∗ Multiplicative ℤ := w₁⁻¹ * w₂
    have hw_ne : w ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
    have hw_cl : w ∈ Subgroup.closure (mifAlphabet S) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₁.1) hw₂.1
    have hw_len : wordLength (mifAlphabet S) w ≤ 2 * n := by
      calc
        wordLength (mifAlphabet S) (w₁⁻¹ * w₂)
            ≤ wordLength (mifAlphabet S) w₁⁻¹ + wordLength (mifAlphabet S) w₂ :=
          wordLength_mul_le_of_mem_closure (Subgroup.inv_mem _ hw₁.1) hw₂.1
        _ = wordLength (mifAlphabet S) w₁ + wordLength (mifAlphabet S) w₂ := by
          rw [wordLength_inv]
        _ ≤ n + n := Nat.add_le_add hw₁.2 hw₂.2
        _ = 2 * n := by ring
    have hw_eval1 : φ w = 1 := by
      simp [w, map_mul, map_inv, heq]
    have hu_ne : coprodFreeGroupEquiv w ≠ 1 := by
      simpa [map_eq_one_iff _ coprodFreeGroupEquiv.injective] using hw_ne
    obtain ⟨s, hs, hsu⟩ := FreeGroup.exists_isSyllableNormal (coprodFreeGroupEquiv w)
    have hs_ne : s ≠ [] := by
      rintro rfl
      exact hu_ne (by simpa using hsu.symm)
    have hsum_le : (s.map fun p ↦ p.2.natAbs).sum ≤ 2 * n := by
      calc
        (s.map fun p ↦ p.2.natAbs).sum
            ≤ FreeGroup.wordLength (FreeGroup.syllableProd s) :=
          sum_natAbs_le_wordLength_of_isSyllableNormal hs
        _ = FreeGroup.wordLength (coprodFreeGroupEquiv w) := by rw [hsu]
        _ ≤ wordLength (mifAlphabet S) w := hcoprod_bd w hw_cl
        _ ≤ 2 * n := hw_len
    have hsmall : ∀ p ∈ s, (p.2.natAbs : ℤ) < m := by
      intro p hp
      have hp_le : p.2.natAbs ≤ (s.map fun q ↦ q.2.natAbs).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hp_le' : (p.2.natAbs : ℤ) ≤ 2 * (n : ℤ) := by exact_mod_cast hp_le.trans hsum_le
      dsimp only [m]
      linarith
    obtain ⟨t, ht_norm, ht_prod, _, ht_one, ht_none, ht_zero⟩ :=
      eval_syllableProd_normal_of_small (by dsimp only [m]; positivity) s hs hsmall
    have ht_ne : t ≠ [] := by
      cases s with
      | nil => exact absurd rfl hs_ne
      | cons p s' =>
        rcases p with ⟨_ | i, e⟩
        · obtain ⟨t', rfl⟩ := ht_none e s' rfl
          simp
        · fin_cases i
          · rcases ht_zero e s' rfl with ⟨t', rfl⟩ | ⟨_, _, _, t', rfl⟩ <;> simp
          · obtain ⟨t', rfl⟩ := ht_one e s' rfl
            simp
    have hφ_eq : φ w = FreeGroup.syllableProd t := by
      rw [ht_prod, hsu]
      exact (lift_option_coprodFreeGroupEquiv w x).symm
    exact syllableProd_ne_one_of_isSyllableNormal ht_norm ht_ne (hφ_eq.symm.trans hw_eval1)
  · refine ⟨hgen ▸ Subgroup.mem_top _, ?_⟩
    have hnat : wordLength S (φ w) ≤ (6 * n + 6) * n :=
      (hword_bd w hwcl).trans (Nat.mul_le_mul_left _ hwlen)
    have hreal : (wordLength S (φ w) : ℝ) ≤ ((6 * n + 6) * n : ℕ) := by exact_mod_cast hnat
    dsimp only [f]
    push_cast at hreal ⊢
    linarith

end Witnesses

end Group

end PaperLib
