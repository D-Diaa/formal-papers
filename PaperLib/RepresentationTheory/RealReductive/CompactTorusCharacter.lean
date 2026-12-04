module

public import Mathlib

/-!
# Harish-Chandra Discrete-Series Characters on the Compact Torus of $\mathrm{U}(p, q)$

This module develops Harish-Chandra's equal-rank discrete-series character formula on the compact
Cartan subgroup $T = \mathrm{U}(1)^p \times \mathrm{U}(1)^q \subset K = \mathrm{U}(p) \times
\mathrm{U}(q)$ of $G = \mathrm{U}(p, q)$:

1. **Equal-rank unitary Cartan slices and dimensional invariants**: `UnitaryTorusSlice`,
   `IsUnitaryTorusSlice`, `unitarySplitRank`, `unitaryTotalRank`, `hcUnitarySign`, and
   `negTorusSlice`.
2. **Trigonometric Weyl denominators and compact Weyl symmetry**: `orderedPairs`,
   `compactWeylDenom`, `noncompactWeylDenom`, `weylTorusDenom`, `IsRegularTorus`, `actTorusSlice`,
   and `compactWeylSign`, with $W_K$-invariance of $\Delta_{\mathfrak{p}}$ and $W_K$-skew-invariance
   of $\Delta_K$ and $\Delta_G$.
3. **Harish-Chandra parameters and discrete-series torus characters**: `HarishChandraParam`,
   `IsRegularHCParam`, `torusPairing`, `blockWeylAlt`, `weylExpMatrix`, `alternatingWeylNum`, and
   `harishChandraTorusChar`, with $W_K$-invariance on $T^{\mathrm{reg}}$, compact wall vanishing,
   numerator bounds, compact $q = 0$ reduction, and conjugation symmetries.
4. **Closed ground instances and wall-vanishing sharpness**: closed regular slices and parameters
   in signatures $(2, 2)$, $(3, 2)$, and $(2, 3)$, exact evaluation on $\mathrm{U}(2, 2)$, and
   compact-wall vanishing sharpness `harishChandra_wall_sharpness`.

## Main declarations

* `UnitaryTorusSlice`, `IsUnitaryTorusSlice`, `unitarySplitRank`, `unitaryTotalRank`,
  `hcUnitarySign`
* `compactWeylDenom`, `noncompactWeylDenom`, `weylTorusDenom`, `IsRegularTorus`, `actTorusSlice`,
  `compactWeylSign`
* `HarishChandraParam`, `IsRegularHCParam`, `torusPairing`, `alternatingWeylNum`,
  `harishChandraTorusChar`, `harishChandraTorusChar_act`, `harishChandra_wall_sharpness`

## Source correspondence

* Harish-Chandra (1966), *Discrete series for semisimple Lie groups. II. Explicit determination of
  the characters*, Acta Math. 116, 1–111.
* A. W. Knapp (1986), *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Math. Ser. 36, Princeton Univ. Press, Chapters IX and XII.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.CompactTorusCharacter

/-! ### 1. Equal-Rank Unitary Signature and Compact Torus Slices -/

/-- Diagonal compact Cartan slice of $\mathrm{U}(p, q)$. -/
structure UnitaryTorusSlice (p q : ℕ) where
  /-- Eigenangles $(\theta_1, \dots, \theta_p)$ on $\mathrm{U}(1)^p$. -/
  compactAngles : Fin p → ℝ
  /-- Eigenangles $(\varphi_1, \dots, \varphi_q)$ on $\mathrm{U}(1)^q$. -/
  noncompactAngles : Fin q → ℝ
  /-- Real dimension of $\mathfrak{k} = \mathfrak{u}(p) \oplus \mathfrak{u}(q)$. -/
  compactDim : ℕ
  /-- Real dimension of the noncompact Cartan complement $\mathfrak{p}$. -/
  noncompactDim : ℕ

/-- Extensionality for diagonal compact Cartan slices of $\mathrm{U}(p, q)$. -/
@[scoped ext]
theorem UnitaryTorusSlice.ext {p q : ℕ} {T₁ T₂ : UnitaryTorusSlice p q}
    (hc : T₁.compactAngles = T₂.compactAngles) (hnc : T₁.noncompactAngles = T₂.noncompactAngles)
    (hcd : T₁.compactDim = T₂.compactDim) (hncd : T₁.noncompactDim = T₂.noncompactDim) :
    T₁ = T₂ := by
  cases T₁
  cases T₂
  subst hc hnc hcd hncd
  rfl

/-- Signature admissibility for a noncompact Cartan slice of $\mathrm{U}(p, q)$. -/
def IsUnitaryTorusSlice {p q : ℕ} (T : UnitaryTorusSlice p q) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ T.compactDim = p ^ 2 + q ^ 2 ∧ T.noncompactDim = 2 * p * q

/-- Rank bound, evenness of $\dim \mathfrak{p}$, and ambient dimension $(p + q)^2$. -/
theorem IsUnitaryTorusSlice.ambient_dim_eq {p q : ℕ} {T : UnitaryTorusSlice p q}
    (hT : IsUnitaryTorusSlice T) :
    2 ≤ p + q ∧ Even T.noncompactDim ∧ T.compactDim + T.noncompactDim = (p + q) ^ 2 := by
  rcases hT with ⟨hp, hq, hcd, hncd⟩
  refine ⟨by omega, ⟨p * q, ?_⟩, ?_⟩
  · rw [hncd]
    ring
  · rw [hcd, hncd]
    ring

/-- Real split rank $\mathrm{rk}_{\mathbb{R}} \mathrm{U}(p, q) = \min(p, q)$. -/
def unitarySplitRank (p q : ℕ) : ℕ := min p q

/-- Ambient Cartan rank $\mathrm{rk} \, \mathrm{U}(p, q) = p + q$. -/
def unitaryTotalRank (p q : ℕ) : ℕ := p + q

/-- Symmetry and tube-rank inequality $2 \min(p, q) \le p + q$ for `unitarySplitRank`. -/
theorem unitarySplitRank_bounds (p q : ℕ) :
    unitarySplitRank p q = unitarySplitRank q p ∧
      2 * unitarySplitRank p q ≤ unitaryTotalRank p q ∧
      (2 * unitarySplitRank p q = unitaryTotalRank p q ↔ p = q) := by
  rw [unitarySplitRank, unitarySplitRank, unitaryTotalRank]
  exact ⟨min_comm p q, by omega, by omega⟩

/-- Compact-group specialization $q = 0$ has real split rank zero. -/
@[scoped simp]
theorem unitarySplitRank_zero_right (p : ℕ) : unitarySplitRank p 0 = 0 := Nat.min_zero p

/-- Harish-Chandra parity sign $(-1)^{\frac{1}{2}\dim(G/K)} = (-1)^{p q}$ of $\mathrm{U}(p, q)$. -/
noncomputable def hcUnitarySign (p q : ℕ) : ℝ := (-1 : ℝ) ^ (p * q)

/-- Harish-Chandra's unitary sign squares to $1$. -/
@[scoped simp]
theorem hcUnitarySign_sq (p q : ℕ) : hcUnitarySign p q ^ 2 = 1 := by
  rw [hcUnitarySign, ← pow_mul, mul_comm (p * q) 2, pow_mul]
  norm_num

/-- Harish-Chandra's unitary sign is symmetric in $(p, q)$ and nonzero. -/
theorem hcUnitarySign_symm_ne_zero (p q : ℕ) :
    hcUnitarySign p q = hcUnitarySign q p ∧ hcUnitarySign p q ≠ 0 :=
  ⟨by rw [hcUnitarySign, hcUnitarySign, mul_comm], pow_ne_zero (p * q) (by norm_num)⟩

/-- Compact-group specialization $q = 0$ yields Harish-Chandra sign $+1$. -/
@[scoped simp]
theorem hcUnitarySign_zero_right (p : ℕ) : hcUnitarySign p 0 = 1 := by
  rw [hcUnitarySign, mul_zero, pow_zero]

/-- Evenness of $2(pq) = \dim_{\mathbb{R}}(G/K)$. -/
theorem even_two_mul_prod (p q : ℕ) : Even (2 * (p * q)) := ⟨p * q, by ring⟩

/-- Identification of `hcUnitarySign p q` with $(-1)^{(2pq)/2}$ under `Even (2 * (p * q))`. -/
theorem hcUnitarySign_even_half (p q : ℕ) (heven : Even (2 * (p * q))) :
    hcUnitarySign p q = (-1 : ℝ) ^ ((2 * (p * q)) / 2) := by
  rcases heven with ⟨k, hk⟩
  have hdiv : (2 * (p * q)) / 2 = p * q := by omega
  rw [hdiv, hcUnitarySign]

/-- Identification of `hcUnitarySign p q` with $(-1)^{\mathrm{noncompactDim}(T) / 2}$. -/
theorem hcUnitarySign_noncompactDim_half {p q : ℕ} {T : UnitaryTorusSlice p q}
    (hT : IsUnitaryTorusSlice T) (heven : Even T.noncompactDim) :
    hcUnitarySign p q = (-1 : ℝ) ^ (T.noncompactDim / 2) := by
  rcases hT with ⟨_, _, _, hncd⟩
  have hmul : 2 * p * q = 2 * (p * q) := by ring
  rcases heven with ⟨k, hk⟩
  rw [hncd, hmul] at hk ⊢
  have hdiv : 2 * (p * q) / 2 = p * q := by omega
  rw [hdiv, hcUnitarySign]

/-- Torus inversion $T \mapsto -T$ negating all compact and noncompact-block eigenangles. -/
def negTorusSlice {p q : ℕ} (T : UnitaryTorusSlice p q) : UnitaryTorusSlice p q where
  compactAngles i := -T.compactAngles i
  noncompactAngles a := -T.noncompactAngles a
  compactDim := T.compactDim
  noncompactDim := T.noncompactDim

/-- Torus inversion `negTorusSlice` is an involution preserving `IsUnitaryTorusSlice`. -/
theorem negTorusSlice_involutive {p q : ℕ} (T : UnitaryTorusSlice p q) :
    negTorusSlice (negTorusSlice T) = T ∧
      (IsUnitaryTorusSlice (negTorusSlice T) ↔ IsUnitaryTorusSlice T) :=
  ⟨UnitaryTorusSlice.ext (funext fun i ↦ neg_neg (T.compactAngles i))
    (funext fun a ↦ neg_neg (T.noncompactAngles a)) rfl rfl, Iff.rfl⟩

/-! ### 2. Positive Root Counts, Trigonometric Weyl Denominator, and Compact Weyl Group -/

/-- Ordered index pairs $(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n$ with $i < j$,
parametrizing the positive roots of a compact unitary block $\mathrm{U}(n)$. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij ↦ ij.1 < ij.2)

/-- Twice the number of positive roots of $\mathrm{U}(n)$ equals $n(n - 1)$ whenever $n \ge 1$. -/
theorem two_mul_card_orderedPairs (n : ℕ) (hn : 1 ≤ n) :
    2 * (orderedPairs n).card = n * (n - 1) := by
  let s₂ : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij ↦ ij.2 < ij.1)
  let sd : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij ↦ ij.1 = ij.2)
  have hdisj12 : Disjoint (orderedPairs n) s₂ :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisjd : Disjoint (orderedPairs n ∪ s₂) sd := by
    rw [Finset.disjoint_left]
    intro ij h12 hd
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hd).2
    · exact ne_of_gt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hd).2
  have huniv : (orderedPairs n ∪ s₂) ∪ sd = Finset.univ := by
    ext ij
    simp only [orderedPairs, s₂, sd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy ij.1 ij.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hcard21 : s₂.card = (orderedPairs n).card := by
    refine Finset.card_bij (fun ij _ ↦ (ij.2, ij.1))
      (fun _ hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      fun ij hij ↦ ⟨(ij.2, ij.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩, Prod.eta ij⟩
  have hcardd : sd.card = n := by
    have hbij : sd.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij (fun ij _ ↦ ij.1) (fun ij _ ↦ Finset.mem_univ ij.1)
        (fun _ h1 _ h2 heq ↦ Prod.ext heq
          ((Finset.mem_filter.mp h1).2.symm.trans (heq.trans (Finset.mem_filter.mp h2).2)))
        fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have htot := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdisjd, Finset.card_union_of_disjoint hdisj12, hcard21,
    hcardd, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hpred : n * (n - 1) + n = n * n := by
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  omega

/-- For $n \ge 1$, the product $n(n - 1)$ is even. -/
theorem even_mul_pred (n : ℕ) (hn : 1 ≤ n) : Even (n * (n - 1)) := by
  refine ⟨(orderedPairs n).card, ?_⟩
  have h := two_mul_card_orderedPairs n hn
  omega

/-- Guarded positive-root cardinality $|\Phi^+(\mathrm{U}(n))| = n(n - 1) / 2$ for $n \ge 1$. -/
theorem card_orderedPairs (n : ℕ) (hn : 1 ≤ n) (heven : Even (n * (n - 1))) :
    (orderedPairs n).card = (n * (n - 1)) / 2 := by
  rcases heven with ⟨k, hk⟩
  have h := two_mul_card_orderedPairs n hn
  omega

/-- Partition of the positive roots of $\mathfrak{gl}_{p+q}(\mathbb{C})$ into compact positive
roots of $\mathrm{U}(p) \times \mathrm{U}(q)$ and $p q$ positive noncompact roots, together with
the compact root-space dimension identity $\dim_{\mathbb{R}} \mathfrak{k} = (p + q) +
2|\Phi_K^+|$. -/
theorem positive_root_decomposition {p q : ℕ} {T : UnitaryTorusSlice p q}
    (hT : IsUnitaryTorusSlice T) :
    (orderedPairs p).card + (orderedPairs q).card + p * q = (orderedPairs (p + q)).card ∧
      T.compactDim = (p + q) + 2 * ((orderedPairs p).card + (orderedPairs q).card) := by
  rcases hT with ⟨hp, hq, hcd, _⟩
  have hpq : 1 ≤ p + q := by omega
  have hp2 := two_mul_card_orderedPairs p hp
  have hq2 := two_mul_card_orderedPairs q hq
  have hpq2 := two_mul_card_orderedPairs (p + q) hpq
  have hring : p * (p - 1) + q * (q - 1) + 2 * (p * q) = (p + q) * (p + q - 1) ∧
      (p + q) + (p * (p - 1) + q * (q - 1)) = p ^ 2 + q ^ 2 := by
    rcases p with _ | p'
    · omega
    · rcases q with _ | q'
      · omega
      · have hsub : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
        simp only [Nat.add_sub_cancel, hsub]
        exact ⟨by ring, by ring⟩
  refine ⟨by omega, ?_⟩
  rw [hcd]
  omega

/-- Positive compact root Weyl denominator $\Delta_K(T)$ on the compact Cartan slice $T$, defined
as the product over $i < j$ in $\mathrm{Fin}\,p$ of $2 \sin((\theta_i - \theta_j)/2)$ times the
product over $a < b$ in $\mathrm{Fin}\,q$ of $2 \sin((\varphi_a - \varphi_b)/2)$. -/
noncomputable def compactWeylDenom {p q : ℕ} (T : UnitaryTorusSlice p q) : ℝ :=
  (∏ ij ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun ij ↦ ij.1 < ij.2),
    2 * Real.sin ((T.compactAngles ij.1 - T.compactAngles ij.2) / 2)) *
  (∏ ab ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun ab ↦ ab.1 < ab.2),
    2 * Real.sin ((T.noncompactAngles ab.1 - T.noncompactAngles ab.2) / 2))

/-- Positive noncompact root Weyl denominator $\Delta_{\mathfrak{p}}(T)$ on the compact Cartan
slice $T$, defined as $\prod_{i \in \mathrm{Fin}\,p} \prod_{a \in \mathrm{Fin}\,q}
2 \sin((\theta_i - \varphi_a)/2)$. -/
noncomputable def noncompactWeylDenom {p q : ℕ} (T : UnitaryTorusSlice p q) : ℝ :=
  ∏ i : Fin p, ∏ a : Fin q,
    2 * Real.sin ((T.compactAngles i - T.noncompactAngles a) / 2)

/-- Full ambient trigonometric Weyl denominator $\Delta_G(T) = \Delta_K(T) \Delta_{\mathfrak{p}}(T)$
of $\mathrm{U}(p, q)$ on the diagonal compact Cartan subgroup. -/
noncomputable def weylTorusDenom {p q : ℕ} (T : UnitaryTorusSlice p q) : ℝ :=
  compactWeylDenom T * noncompactWeylDenom T

/-- Regularity of a compact Cartan element $T$ in $\mathrm{U}(p, q)$, defined by nonvanishing of
the full trigonometric Weyl denominator $\Delta_G(T) \neq 0$. -/
def IsRegularTorus {p q : ℕ} (T : UnitaryTorusSlice p q) : Prop :=
  weylTorusDenom T ≠ 0

/-- Identification of `compactWeylDenom` with products indexed by `orderedPairs p` and
`orderedPairs q`. -/
theorem compactWeylDenom_orderedPairs {p q : ℕ} (T : UnitaryTorusSlice p q) :
    compactWeylDenom T =
      (∏ ij ∈ orderedPairs p,
        2 * Real.sin ((T.compactAngles ij.1 - T.compactAngles ij.2) / 2)) *
      (∏ ab ∈ orderedPairs q,
        2 * Real.sin ((T.noncompactAngles ab.1 - T.noncompactAngles ab.2) / 2)) :=
  rfl

/-- Characterization of `IsRegularTorus T` by simultaneous nonvanishing of both compact and
noncompact Weyl denominator factors. -/
theorem isRegularTorus_iff_factors {p q : ℕ} (T : UnitaryTorusSlice p q) :
    IsRegularTorus T ↔ compactWeylDenom T ≠ 0 ∧ noncompactWeylDenom T ≠ 0 := by
  rw [IsRegularTorus, weylTorusDenom, mul_ne_zero_iff]

private lemma injective_of_orderedPairs_sin_ne_zero {n : ℕ} {f : Fin n → ℝ}
    (hprod : (∏ ij ∈ orderedPairs n, 2 * Real.sin ((f ij.1 - f ij.2) / 2)) ≠ 0) :
    Function.Injective f := by
  rw [Finset.prod_ne_zero_iff] at hprod
  intro i j hij
  by_contra hne
  have hmem_or : (i, j) ∈ orderedPairs n ∨ (j, i) ∈ orderedPairs n := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  rcases hmem_or with hm | hm
  · have hfac := hprod (i, j) hm
    rw [hij, sub_self, zero_div, Real.sin_zero, mul_zero] at hfac
    exact hfac rfl
  · have hfac := hprod (j, i) hm
    rw [hij, sub_self, zero_div, Real.sin_zero, mul_zero] at hfac
    exact hfac rfl

/-- Every regular torus slice has injective compact angles, injective noncompact-block angles, and
disjoint compact and noncompact-block angle spectra. -/
theorem IsRegularTorus.angles_disjoint {p q : ℕ} {T : UnitaryTorusSlice p q}
    (hreg : IsRegularTorus T) :
    Function.Injective T.compactAngles ∧
      Function.Injective T.noncompactAngles ∧
      (∀ i a, T.compactAngles i ≠ T.noncompactAngles a) := by
  rw [isRegularTorus_iff_factors, compactWeylDenom_orderedPairs T, mul_ne_zero_iff] at hreg
  rcases hreg with ⟨⟨hcp, hcq⟩, hnoncomp⟩
  refine ⟨injective_of_orderedPairs_sin_ne_zero hcp,
    injective_of_orderedPairs_sin_ne_zero hcq, ?_⟩
  rw [noncompactWeylDenom, Finset.prod_ne_zero_iff] at hnoncomp
  intro i a hia
  have hi := hnoncomp i (Finset.mem_univ i)
  rw [Finset.prod_ne_zero_iff] at hi
  have hfac := hi a (Finset.mem_univ a)
  rw [hia, sub_self, zero_div, Real.sin_zero, mul_zero] at hfac
  exact hfac rfl

/-- Action of the compact Weyl group $W_K = \mathfrak{S}_p \times \mathfrak{S}_q$ on a compact
torus slice $T$, permuting compact angles by $w_1^{-1}$ and noncompact angles by $w_2^{-1}$. -/
def actTorusSlice {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (T : UnitaryTorusSlice p q) : UnitaryTorusSlice p q where
  compactAngles := T.compactAngles ∘ w.1.symm
  noncompactAngles := T.noncompactAngles ∘ w.2.symm
  compactDim := T.compactDim
  noncompactDim := T.noncompactDim

/-- Identity action law for `actTorusSlice`. -/
@[scoped simp]
theorem actTorusSlice_one {p q : ℕ} (T : UnitaryTorusSlice p q) :
    actTorusSlice 1 T = T :=
  UnitaryTorusSlice.ext rfl rfl rfl rfl

/-- Left multiplicative action law and admissibility preservation for `actTorusSlice` under the
compact Weyl group $W_K = \mathfrak{S}_p \times \mathfrak{S}_q$. -/
theorem actTorusSlice_mul {p q : ℕ}
    (w₁ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    actTorusSlice (w₁ * w₂) T = actTorusSlice w₁ (actTorusSlice w₂ T) ∧
      (IsUnitaryTorusSlice (actTorusSlice w₁ T) ↔ IsUnitaryTorusSlice T) :=
  ⟨UnitaryTorusSlice.ext rfl rfl rfl rfl, Iff.rfl⟩

/-- Sign character $\varepsilon_K(w) = \mathrm{sgn}(w_1) \mathrm{sgn}(w_2) \in \{\pm 1\} \subset
\mathbb{Z}$ of the compact Weyl group $W_K = \mathfrak{S}_p \times \mathfrak{S}_q$. -/
def compactWeylSign {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : ℤ :=
  (Equiv.Perm.sign w.1 : ℤ) * (Equiv.Perm.sign w.2 : ℤ)

/-- Sign of the identity compact Weyl group element equals $1$. -/
@[scoped simp]
theorem compactWeylSign_one (p q : ℕ) :
    compactWeylSign (1 : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) = 1 := by
  simp [compactWeylSign]

/-- Multiplicativity and inversion invariance of `compactWeylSign` on $W_K$. -/
theorem compactWeylSign_mul {p q : ℕ}
    (w₁ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactWeylSign (w₁ * w₂) = compactWeylSign w₁ * compactWeylSign w₂ ∧
      compactWeylSign w₁⁻¹ = compactWeylSign w₁ := by
  refine ⟨?_, by simp [compactWeylSign]⟩
  simp only [compactWeylSign, Prod.fst_mul, Prod.snd_mul, Equiv.Perm.sign_mul, Units.val_mul]
  ring

/-- Every compact Weyl sign satisfies $\varepsilon_K(w)^2 = 1$ in $\mathbb{Z}$. -/
@[scoped simp]
theorem compactWeylSign_sq {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    compactWeylSign w ^ 2 = 1 := by
  have hu : ∀ u : ℤˣ, (u : ℤ) ^ 2 = 1 := by
    intro u
    rcases Int.units_eq_one_or u with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  calc
    compactWeylSign w ^ 2
        = ((Equiv.Perm.sign w.1 : ℤ) ^ 2) * ((Equiv.Perm.sign w.2 : ℤ) ^ 2) := by
          rw [compactWeylSign]
          ring
    _ = 1 := by rw [hu (Equiv.Perm.sign w.1), hu (Equiv.Perm.sign w.2), mul_one]

/-- Complex cast of `compactWeylSign w` squares to $1$ and is nonzero. -/
theorem compactWeylSign_complex_sq {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    (compactWeylSign w : ℂ) ^ 2 = 1 ∧ (compactWeylSign w : ℂ) ≠ 0 := by
  have hsq : (compactWeylSign w : ℂ) ^ 2 = 1 := by exact_mod_cast compactWeylSign_sq w
  refine ⟨hsq, fun hz ↦ ?_⟩
  rw [hz, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

/-- $W_K$-invariance of the noncompact Weyl denominator $\Delta_{\mathfrak{p}}(w \cdot T) =
\Delta_{\mathfrak{p}}(T)$. -/
theorem noncompactWeylDenom_act {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    noncompactWeylDenom (actTorusSlice w T) = noncompactWeylDenom T := by
  simp only [noncompactWeylDenom, actTorusSlice, Function.comp_apply]
  refine (Equiv.prod_comp w.1.symm (fun i ↦
    ∏ a : Fin q, 2 * Real.sin ((T.compactAngles i - T.noncompactAngles (w.2.symm a)) / 2))).trans
    ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Equiv.prod_comp w.2.symm (fun a ↦
    2 * Real.sin ((T.compactAngles i - T.noncompactAngles a) / 2))

private def ordPairImage {n : ℕ} (σ : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) :
    Fin n × Fin n :=
  if σ ij.1 < σ ij.2 then (σ ij.1, σ ij.2) else (σ ij.2, σ ij.1)

private def invSign (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℤˣ :=
  ∏ ij ∈ orderedPairs n, if σ ij.1 < σ ij.2 then (1 : ℤˣ) else (-1 : ℤˣ)

private lemma ordPairImage_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {ij : Fin n × Fin n}
    (hij : ij ∈ orderedPairs n) : ordPairImage σ ij ∈ orderedPairs n := by
  rw [orderedPairs, Finset.mem_filter] at hij ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hne : σ ij.1 ≠ σ ij.2 := σ.injective.ne (ne_of_lt hij.2)
  rw [ordPairImage]
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm

private lemma ordPairImage_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) {ij : Fin n × Fin n}
    (hij : ij ∈ orderedPairs n) :
    ordPairImage σ.symm (ordPairImage σ ij) = ij := by
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  dsimp only [ordPairImage]
  split_ifs with h1 h2 h3
  · exact Prod.ext (Equiv.symm_apply_apply σ ij.1) (Equiv.symm_apply_apply σ ij.2)
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
    exact False.elim (h2 hlt)
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h3
    exact False.elim (lt_asymm hlt h3)
  · exact Prod.ext (Equiv.symm_apply_apply σ ij.1) (Equiv.symm_apply_apply σ ij.2)

private lemma units_val_finset_prod {ι : Type*} (s : Finset ι) (u : ι → ℤˣ) :
    ((∏ x ∈ s, u x : ℤˣ) : ℤ) = ∏ x ∈ s, (u x : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Units.val_mul, ih]

private lemma prod_orderedPairs_skew_invSign {n : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ∀ x y, g x y = -g y x) (f : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ ij ∈ orderedPairs n, g (f (σ ij.1)) (f (σ ij.2))) =
      ((invSign n σ : ℤ) : ℝ) * ∏ ij ∈ orderedPairs n, g (f ij.1) (f ij.2) := by
  have hterm : ∀ ij ∈ orderedPairs n,
      g (f (σ ij.1)) (f (σ ij.2)) =
        (if σ ij.1 < σ ij.2 then (1 : ℝ) else (-1 : ℝ)) *
          g (f (ordPairImage σ ij).1) (f (ordPairImage σ ij).2) := by
    intro ij _
    rw [ordPairImage]
    split_ifs with h
    · simp
    · dsimp only
      rw [hg (f (σ ij.1)) (f (σ ij.2))]
      ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hsign : (∏ ij ∈ orderedPairs n, if σ ij.1 < σ ij.2 then (1 : ℝ) else (-1 : ℝ)) =
      ((invSign n σ : ℤ) : ℝ) := by
    rw [invSign, units_val_finset_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun ij _ ↦ ?_
    split_ifs
    · norm_num
    · norm_num
  have hbij : (∏ ij ∈ orderedPairs n, g (f (ordPairImage σ ij).1) (f (ordPairImage σ ij).2)) =
      ∏ ab ∈ orderedPairs n, g (f ab.1) (f ab.2) := by
    refine Finset.prod_bij (fun ij _ ↦ ordPairImage σ ij)
      (fun _ hij ↦ ordPairImage_mem σ hij) ?_ ?_ (fun _ _ ↦ rfl)
    · intro ij₁ h1 ij₂ h2 heq
      have hleft := congrArg (ordPairImage σ.symm) heq
      rw [ordPairImage_symm σ h1, ordPairImage_symm σ h2] at hleft
      exact hleft
    · intro ab hab
      refine ⟨ordPairImage σ.symm ab, ordPairImage_mem σ.symm hab, ?_⟩
      simpa using ordPairImage_symm σ.symm hab
  rw [hsign, hbij]

private lemma invSign_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    invSign n (σ * τ) = invSign n σ * invSign n τ := by
  let v : ℝ := ∏ ij ∈ orderedPairs n, (((ij.1 : ℕ) : ℝ) - ((ij.2 : ℕ) : ℝ))
  have hv : v ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ij hij
    have hlt : ((ij.1 : ℕ) : ℝ) < ((ij.2 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hij).2
    exact sub_ne_zero.mpr (ne_of_lt hlt)
  have hg : ∀ x y : ℝ, x - y = -(y - x) := fun x y ↦ (neg_sub y x).symm
  have h1 := prod_orderedPairs_skew_invSign hg (fun i : Fin n ↦ ((i : ℕ) : ℝ)) (σ * τ)
  have h2 := prod_orderedPairs_skew_invSign hg (fun i : Fin n ↦ (((σ i) : ℕ) : ℝ)) τ
  have h3 := prod_orderedPairs_skew_invSign hg (fun i : Fin n ↦ ((i : ℕ) : ℝ)) σ
  have hmul : ((invSign n (σ * τ) : ℤ) : ℝ) * v =
      (((invSign n σ * invSign n τ : ℤˣ) : ℤ) : ℝ) * v := by
    calc
      ((invSign n (σ * τ) : ℤ) : ℝ) * v
          = ∏ ij ∈ orderedPairs n,
              ((((σ (τ ij.1)) : ℕ) : ℝ) - (((σ (τ ij.2)) : ℕ) : ℝ)) := h1.symm
      _ = ((invSign n τ : ℤ) : ℝ) *
            ∏ ij ∈ orderedPairs n, ((((σ ij.1) : ℕ) : ℝ) - (((σ ij.2) : ℕ) : ℝ)) := h2
      _ = ((invSign n τ : ℤ) : ℝ) * (((invSign n σ : ℤ) : ℝ) * v) := by rw [h3]
      _ = (((invSign n σ * invSign n τ : ℤˣ) : ℤ) : ℝ) * v := by
            rw [Units.val_mul, Int.cast_mul]
            ring
  exact Units.ext (Int.cast_injective (mul_right_cancel₀ hv hmul))

private def invSignHom (n : ℕ) : Equiv.Perm (Fin n) →* ℤˣ where
  toFun := invSign n
  map_one' := by
    rw [invSign]
    refine Finset.prod_eq_one fun ij hij ↦ ?_
    have hlt := (Finset.mem_filter.mp hij).2
    split_ifs with h
    · rfl
    · exact False.elim (h hlt)
  map_mul' := invSign_mul n

private lemma swap_zero_one_val {n : ℕ} (hn2 : 2 ≤ n) (z : Fin n) :
    ((Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ z : Fin n) : ℕ) =
      if (z : ℕ) = 0 then 1 else if (z : ℕ) = 1 then 0 else (z : ℕ) := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  change (Equiv.swap u₀ u₁ z : ℕ) = _
  by_cases hz0 : z = u₀
  · subst hz0
    simp [u₀, u₁]
  · by_cases hz1 : z = u₁
    · subst hz1
      simp [u₀, u₁]
    · have hv0 : (z : ℕ) ≠ 0 := fun h ↦ hz0 (Fin.ext h)
      have hv1 : (z : ℕ) ≠ 1 := fun h ↦ hz1 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne hz0 hz1]
      simp [hv0, hv1]

private lemma invSign_swap {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    invSign n (Equiv.swap x y) = -1 := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hval_ne : (x : ℕ) ≠ (y : ℕ) := Fin.val_ne_of_ne hxy
  have hn2 : 2 ≤ n := by omega
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [u₀, u₁] at hv
    omega
  have heq_conj : invSignHom n (Equiv.swap x y) = invSignHom n (Equiv.swap u₀ u₁) :=
    isConj_iff_eq.mp ((invSignHom n).map_isConj (Equiv.Perm.isConj_swap hxy hu01))
  change invSignHom n (Equiv.swap x y) = -1
  rw [heq_conj]
  change invSign n (Equiv.swap u₀ u₁) = -1
  rw [invSign]
  have hmem01 : (u₀, u₁) ∈ orderedPairs n := by
    rw [orderedPairs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Fin.lt_def]
    dsimp [u₀, u₁]
    omega
  rw [Finset.prod_eq_single (u₀, u₁)]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with hbad
    · rw [Fin.lt_def] at hbad
      dsimp [u₀, u₁] at hbad
      omega
    · rfl
  · intro ij hij hne
    have hij_lt : (ij.1 : ℕ) < (ij.2 : ℕ) := (Finset.mem_filter.mp hij).2
    have hnot_pair : ¬ ((ij.1 : ℕ) = 0 ∧ (ij.2 : ℕ) = 1) := by
      rintro ⟨h0, h1⟩
      exact hne (Prod.ext (Fin.ext h0) (Fin.ext h1))
    have hlt_swap : Equiv.swap u₀ u₁ ij.1 < Equiv.swap u₀ u₁ ij.2 := by
      rw [Fin.lt_def]
      change ((Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ij.1 : Fin n) : ℕ) <
        ((Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ij.2 : Fin n) : ℕ)
      rw [swap_zero_one_val hn2 ij.1, swap_zero_one_val hn2 ij.2]
      split_ifs
      all_goals omega
    simp only [hlt_swap, ↓reduceIte]
  · intro habs
    exact False.elim (habs hmem01)

private lemma invSign_eq_sign (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    invSign n σ = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    change invSignHom n 1 = Equiv.Perm.sign 1
    simp
  | swap_mul τ x y hxy ih =>
    rw [invSign_mul, Equiv.Perm.sign_mul, invSign_swap hxy, Equiv.Perm.sign_swap hxy, ih]

private lemma prod_orderedPairs_sin_perm {n : ℕ} (f : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ ij ∈ orderedPairs n, 2 * Real.sin ((f (σ ij.1) - f (σ ij.2)) / 2)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ ij ∈ orderedPairs n, 2 * Real.sin ((f ij.1 - f ij.2) / 2) := by
  have hg : ∀ x y : ℝ, 2 * Real.sin ((x - y) / 2) = -(2 * Real.sin ((y - x) / 2)) := by
    intro x y
    have hsub : (x - y) / 2 = -((y - x) / 2) := by ring
    rw [hsub, Real.sin_neg, mul_neg]
  rw [prod_orderedPairs_skew_invSign hg f σ, invSign_eq_sign]

/-- $W_K$-skew-invariance of the compact Weyl denominator:
$\Delta_K(w \cdot T) = \varepsilon_K(w) \, \Delta_K(T)$ for all $w \in W_K$. -/
theorem compactWeylDenom_act {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    compactWeylDenom (actTorusSlice w T) = (compactWeylSign w : ℝ) * compactWeylDenom T := by
  rw [compactWeylDenom_orderedPairs (actTorusSlice w T), compactWeylDenom_orderedPairs T]
  simp only [actTorusSlice, Function.comp_apply]
  rw [prod_orderedPairs_sin_perm T.compactAngles w.1.symm,
    prod_orderedPairs_sin_perm T.noncompactAngles w.2.symm,
    Equiv.Perm.sign_symm, Equiv.Perm.sign_symm, compactWeylSign, Int.cast_mul]
  ring

/-- $W_K$-skew-invariance of the full trigonometric Weyl denominator:
$\Delta_G(w \cdot T) = \varepsilon_K(w) \, \Delta_G(T)$ for all $w \in W_K$. -/
theorem weylTorusDenom_act {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    weylTorusDenom (actTorusSlice w T) = (compactWeylSign w : ℝ) * weylTorusDenom T := by
  rw [weylTorusDenom, weylTorusDenom, compactWeylDenom_act, noncompactWeylDenom_act, mul_assoc]

/-- Regularity on the compact Cartan subgroup is invariant under the compact Weyl group $W_K$. -/
theorem isRegularTorus_act_iff {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    IsRegularTorus (actTorusSlice w T) ↔ IsRegularTorus T := by
  rw [IsRegularTorus, IsRegularTorus, weylTorusDenom_act]
  have hsign : (compactWeylSign w : ℝ) ≠ 0 := by
    have hsq : ((compactWeylSign w : ℝ) ^ 2) = 1 := by exact_mod_cast compactWeylSign_sq w
    intro hz
    rw [hz, zero_pow two_ne_zero] at hsq
    exact zero_ne_one hsq
  exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hsign h⟩

private lemma prod_two_sin_neg {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∏ x ∈ s, 2 * Real.sin ((-u x - -v x) / 2)) =
      (-1 : ℝ) ^ s.card * ∏ x ∈ s, 2 * Real.sin ((u x - v x) / 2) := by
  have hterm : ∀ x ∈ s,
      2 * Real.sin ((-u x - -v x) / 2) = (-1 : ℝ) * (2 * Real.sin ((u x - v x) / 2)) := by
    intro x _
    have hsub : (-u x - -v x) / 2 = -((u x - v x) / 2) := by ring
    rw [hsub, Real.sin_neg]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

/-- Parity transformation of `weylTorusDenom` and invariance of `IsRegularTorus` under torus
inversion `negTorusSlice`. -/
theorem weylTorusDenom_neg {p q : ℕ} (T : UnitaryTorusSlice p q) :
    weylTorusDenom (negTorusSlice T) =
        (-1 : ℝ) ^ ((orderedPairs p).card + (orderedPairs q).card + p * q) *
          weylTorusDenom T ∧
      (IsRegularTorus (negTorusSlice T) ↔ IsRegularTorus T) := by
  have hc : compactWeylDenom (negTorusSlice T) =
      (-1 : ℝ) ^ ((orderedPairs p).card + (orderedPairs q).card) * compactWeylDenom T := by
    rw [compactWeylDenom_orderedPairs (negTorusSlice T), compactWeylDenom_orderedPairs T]
    simp only [negTorusSlice]
    rw [prod_two_sin_neg (orderedPairs p) (fun ij ↦ T.compactAngles ij.1)
        (fun ij ↦ T.compactAngles ij.2),
      prod_two_sin_neg (orderedPairs q) (fun ab ↦ T.noncompactAngles ab.1)
        (fun ab ↦ T.noncompactAngles ab.2), pow_add]
    ring
  have hnc : noncompactWeylDenom (negTorusSlice T) =
      (-1 : ℝ) ^ (p * q) * noncompactWeylDenom T := by
    rw [noncompactWeylDenom, noncompactWeylDenom]
    simp only [negTorusSlice]
    have hinner : ∀ i : Fin p,
        (∏ a : Fin q, 2 * Real.sin ((-T.compactAngles i - -T.noncompactAngles a) / 2)) =
        (-1 : ℝ) ^ q *
          ∏ a : Fin q, 2 * Real.sin ((T.compactAngles i - T.noncompactAngles a) / 2) := fun i ↦ by
      simpa using prod_two_sin_neg (Finset.univ : Finset (Fin q))
        (fun _ ↦ T.compactAngles i) T.noncompactAngles
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm q p]
  have hw : weylTorusDenom (negTorusSlice T) =
      (-1 : ℝ) ^ ((orderedPairs p).card + (orderedPairs q).card + p * q) *
        weylTorusDenom T := by
    rw [weylTorusDenom, weylTorusDenom, hc, hnc, pow_add]
    ring
  have hpm : (-1 : ℝ) ^ ((orderedPairs p).card + (orderedPairs q).card + p * q) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  refine ⟨hw, ?_⟩
  rw [IsRegularTorus, IsRegularTorus, hw]
  exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hpm h⟩

/-- When $q = 0$, the noncompact Weyl denominator equals $1$ and the full Weyl denominator reduces
to the compact Weyl denominator $\Delta_K(T)$. -/
theorem weylTorusDenom_eq_compact_of_zero {p q : ℕ} (hq : q = 0) (T : UnitaryTorusSlice p q) :
    noncompactWeylDenom T = 1 ∧ weylTorusDenom T = compactWeylDenom T := by
  have hempty : (Finset.univ : Finset (Fin q)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun a _ ↦ ?_
    have ha := a.isLt
    omega
  have hnc : noncompactWeylDenom T = 1 := by
    rw [noncompactWeylDenom]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hempty, Finset.prod_empty]
  refine ⟨hnc, ?_⟩
  rw [weylTorusDenom, hnc, mul_one]

/-! ### 3. Harish-Chandra Parameters, Alternating Weyl Sum, and Torus Character Formula -/

/-- Harish-Chandra discrete-series parameter $\Lambda = (\lambda, \mu)$ for $\mathrm{U}(p, q)$
relative to the compact Cartan subgroup $T = \mathrm{U}(1)^p \times \mathrm{U}(1)^q$, storing the
shifted integer weight coordinates $\lambda \in \mathbb{Z}^p$, $\mu \in \mathbb{Z}^q$, and the
squared infinitesimal norm $\|\Lambda\|^2 = \sum_i \lambda_i^2 + \sum_a \mu_a^2$. -/
structure HarishChandraParam (p q : ℕ) where
  /-- Shifted integer coordinates $(\lambda_1, \dots, \lambda_p)$ on the $\mathrm{U}(p)$ block. -/
  compactHarish : Fin p → ℤ
  /-- Shifted integer coordinates $(\mu_1, \dots, \mu_q)$ on the $\mathrm{U}(q)$ block. -/
  noncompactHarish : Fin q → ℤ
  /-- Squared Euclidean norm $\|\Lambda\|^2$ governing the Casimir eigenvalue. -/
  infinitesimalNorm : ℤ

/-- Extensionality for Harish-Chandra discrete-series parameters. -/
@[scoped ext]
theorem HarishChandraParam.ext {p q : ℕ} {L₁ L₂ : HarishChandraParam p q}
    (hc : L₁.compactHarish = L₂.compactHarish)
    (hnc : L₁.noncompactHarish = L₂.noncompactHarish)
    (hn : L₁.infinitesimalNorm = L₂.infinitesimalNorm) : L₁ = L₂ := by
  cases L₁
  cases L₂
  subst hc hnc hn
  rfl

/-- Chamber-dominant regularity of a Harish-Chandra parameter $\Lambda = (\lambda, \mu)$:
strictly decreasing compact coordinates $\lambda_1 > \dots > \lambda_p$ and $\mu_1 > \dots > \mu_q$,
noncompact root regularity $\lambda_i \neq \mu_a$ for all $(i, a)$, and squared norm identity
$\|\Lambda\|^2 = \sum_i \lambda_i^2 + \sum_a \mu_a^2$. -/
def IsRegularHCParam {p q : ℕ} (L : HarishChandraParam p q) : Prop :=
  StrictAnti L.compactHarish ∧
    StrictAnti L.noncompactHarish ∧
    (∀ i a, L.compactHarish i ≠ L.noncompactHarish a) ∧
    L.infinitesimalNorm =
      (∑ i : Fin p, L.compactHarish i ^ 2) + (∑ a : Fin q, L.noncompactHarish a ^ 2)

/-- Every regular Harish-Chandra parameter has non-negative squared infinitesimal norm and pairwise
distinct coordinates within both $\mathrm{U}(p)$ and $\mathrm{U}(q)$ blocks. -/
theorem IsRegularHCParam.inj_norm_nonneg {p q : ℕ} {L : HarishChandraParam p q}
    (hL : IsRegularHCParam L) :
    Function.Injective L.compactHarish ∧
      Function.Injective L.noncompactHarish ∧
      0 ≤ L.infinitesimalNorm := by
  rcases hL with ⟨hc, hnc, _, hnorm⟩
  refine ⟨hc.injective, hnc.injective, ?_⟩
  rw [hnorm]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (L.compactHarish i))
    (Finset.sum_nonneg fun a _ ↦ sq_nonneg (L.noncompactHarish a))

/-- Parameter negation $\Lambda \mapsto -\Lambda$ negating all compact and noncompact-block
coordinates while preserving `infinitesimalNorm`. -/
def negHCParam {p q : ℕ} (L : HarishChandraParam p q) : HarishChandraParam p q where
  compactHarish i := -L.compactHarish i
  noncompactHarish a := -L.noncompactHarish a
  infinitesimalNorm := L.infinitesimalNorm

/-- Scoped finiteness instance for the compact Weyl group $W_K = \mathfrak{S}_p \times
\mathfrak{S}_q$. -/
scoped instance instFiniteCompactWeyl (p q : ℕ) :
    Finite (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :=
  inferInstance

/-- Cardinality $|W_K| = p! \, q!$ of the compact Weyl group of $\mathrm{U}(p, q)$. -/
theorem natCard_compactWeyl (p q : ℕ)
    [Finite (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))] :
    Nat.card (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) = p.factorial * q.factorial := by
  let ft := Fintype.ofFinite (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
  let stdFt : Fintype (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :=
    @instFintypeProd (Equiv.Perm (Fin p)) (Equiv.Perm (Fin q)) inferInstance inferInstance
  rw [@Nat.card_eq_fintype_card _ ft, Subsingleton.elim ft stdFt]
  change @Fintype.card _ stdFt = p.factorial * q.factorial
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Real linear Cartan pairing $\langle \Lambda, T \rangle = \sum_i \lambda_i \theta_i +
\sum_a \mu_a \varphi_a$ between a Harish-Chandra parameter and a compact torus slice. -/
def torusPairing {p q : ℕ} (L : HarishChandraParam p q) (T : UnitaryTorusSlice p q) : ℝ :=
  (∑ i : Fin p, (L.compactHarish i : ℝ) * T.compactAngles i) +
    (∑ a : Fin q, (L.noncompactHarish a : ℝ) * T.noncompactAngles a)

/-- Explicit formula for `torusPairing L (actTorusSlice w⁻¹ T)` and antisymmetry under
`negHCParam` and `negTorusSlice`. -/
theorem torusPairing_symmetries {p q : ℕ} (L : HarishChandraParam p q)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    torusPairing L (actTorusSlice w⁻¹ T) =
        (∑ i : Fin p, (L.compactHarish i : ℝ) * T.compactAngles (w.1 i)) +
          (∑ a : Fin q, (L.noncompactHarish a : ℝ) * T.noncompactAngles (w.2 a)) ∧
      torusPairing (negHCParam L) T = -torusPairing L T ∧
      torusPairing L (negTorusSlice T) = -torusPairing L T := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [torusPairing, negHCParam, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  · simp only [torusPairing, negTorusSlice, mul_neg, Finset.sum_neg_distrib]
    ring

/-- Unary Weyl alternating exponential sum $A_n(\nu, \psi) = \sum_{\sigma \in \mathfrak{S}_n}
\mathrm{sgn}(\sigma) \exp(i \sum_j \nu_j \psi_{\sigma(j)})$ on a single $\mathrm{U}(n)$ block. -/
noncomputable def blockWeylAlt {n : ℕ} (nu : Fin n → ℤ) (psi : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℂ) *
      Complex.exp (Complex.I * ((∑ j : Fin n, (nu j : ℝ) * psi (σ j)) : ℂ))

/-- Exponential Cauchy–Weyl matrix $[\exp(i \nu_j \psi_k)]_{j, k \in \mathrm{Fin}\,n}$ whose
determinant computes the block Weyl alternating sum `blockWeylAlt nu psi`. -/
noncomputable def weylExpMatrix {n : ℕ} (nu : Fin n → ℤ) (psi : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ Complex.exp (Complex.I * (((nu j : ℝ) * psi k : ℝ) : ℂ))

/-- Cauchy–Weyl determinantal identity: `blockWeylAlt nu psi` equals the determinant of
`weylExpMatrix nu psi`. -/
theorem blockWeylAlt_eq_det {n : ℕ} (nu : Fin n → ℤ) (psi : Fin n → ℝ) :
    blockWeylAlt nu psi = (weylExpMatrix nu psi).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply', blockWeylAlt]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hsum : Complex.I * ((∑ j : Fin n, (nu j : ℝ) * psi (σ j)) : ℂ) =
      ∑ j : Fin n, Complex.I * (((nu j : ℝ) * psi (σ j) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

private lemma blockWeylAlt_eq_zero_of_eq {n : ℕ} (nu : Fin n → ℤ) (psi : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (heq : nu i = nu j) :
    blockWeylAlt nu psi = 0 := by
  have hpair : ∀ σ : Equiv.Perm (Fin n),
      (∑ k : Fin n, ((nu k : ℝ) : ℂ) * (psi ((σ * Equiv.swap i j) k) : ℂ)) =
        ∑ k : Fin n, ((nu k : ℝ) : ℂ) * (psi (σ k) : ℂ) := by
    intro σ
    refine (Equiv.sum_comp (Equiv.swap i j) (fun k : Fin n ↦
      ((nu k : ℝ) : ℂ) * (psi (σ (Equiv.swap i j k)) : ℂ))).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnu : nu (Equiv.swap i j k) = nu k := by
      rw [Equiv.swap_apply_def]
      split_ifs with hki hkj
      · rw [hki, heq]
      · rw [hkj, heq]
      · rfl
    rw [hnu, Equiv.swap_apply_self]
  have hneg : blockWeylAlt nu psi = -blockWeylAlt nu psi := by
    nth_rw 1 [blockWeylAlt]
    refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun τ ↦
      (Equiv.Perm.sign τ : ℂ) *
        Complex.exp (Complex.I * ((∑ k : Fin n, (nu k : ℝ) * psi (τ k)) : ℂ)))).symm.trans ?_
    rw [blockWeylAlt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign (σ * Equiv.swap i j) : ℂ) *
        Complex.exp (Complex.I * ((∑ k : Fin n, (nu k : ℝ) * psi ((σ * Equiv.swap i j) k)) : ℂ)) =
      -_
    rw [hpair σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring
  have htwo : (2 : ℂ) * blockWeylAlt nu psi = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Complex alternating Weyl numerator $N_\Lambda(T) = \sum_{w \in W_K} \varepsilon_K(w)
\exp(i \langle \Lambda, w^{-1} \cdot T \rangle)$ in Harish-Chandra's torus character formula. -/
noncomputable def alternatingWeylNum {p q : ℕ}
    (L : HarishChandraParam p q) (T : UnitaryTorusSlice p q) : ℂ :=
  ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
    (compactWeylSign w : ℂ) *
      Complex.exp (Complex.I * (torusPairing L (actTorusSlice w⁻¹ T) : ℂ))

/-- Factorization of `alternatingWeylNum L T` as the product of the $\mathrm{U}(p)$ and
$\mathrm{U}(q)$ block Weyl alternating sums `blockWeylAlt`, and hence as a product of two
Cauchy–Weyl determinants. -/
theorem alternatingWeylNum_factorization {p q : ℕ}
    (L : HarishChandraParam p q) (T : UnitaryTorusSlice p q) :
    alternatingWeylNum L T =
        blockWeylAlt L.compactHarish T.compactAngles *
          blockWeylAlt L.noncompactHarish T.noncompactAngles ∧
      alternatingWeylNum L T =
        (weylExpMatrix L.compactHarish T.compactAngles).det *
          (weylExpMatrix L.noncompactHarish T.noncompactAngles).det := by
  have hfac : alternatingWeylNum L T =
      blockWeylAlt L.compactHarish T.compactAngles *
        blockWeylAlt L.noncompactHarish T.noncompactAngles := by
    rw [alternatingWeylNum, Fintype.sum_prod_type, blockWeylAlt, blockWeylAlt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * (torusPairing L (actTorusSlice (σ₁, σ₂)⁻¹ T) : ℂ)) =
        Complex.exp (Complex.I * ((∑ i : Fin p, (L.compactHarish i : ℝ) *
          T.compactAngles (σ₁ i)) : ℂ)) *
        Complex.exp (Complex.I * ((∑ a : Fin q, (L.noncompactHarish a : ℝ) *
          T.noncompactAngles (σ₂ a)) : ℂ)) := by
      rw [(torusPairing_symmetries L (σ₁, σ₂) T).1]
      dsimp only
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      push_cast
      rfl
    rw [hexp, compactWeylSign, Int.cast_mul]
    ring
  refine ⟨hfac, ?_⟩
  rw [hfac, blockWeylAlt_eq_det, blockWeylAlt_eq_det]

/-- Harish-Chandra's discrete-series character formula on the compact Cartan subgroup of
$\mathrm{U}(p, q)$:
$\Theta_\Lambda(T) = (-1)^{p q} \, N_\Lambda(T) / \Delta_G(T)$. -/
noncomputable def harishChandraTorusChar {p q : ℕ}
    (L : HarishChandraParam p q) (T : UnitaryTorusSlice p q) : ℂ :=
  (hcUnitarySign p q : ℂ) * alternatingWeylNum L T / (weylTorusDenom T : ℂ)

/-- $W_K$-skew-invariance of the alternating Weyl numerator:
$N_\Lambda(w \cdot T) = \varepsilon_K(w) \, N_\Lambda(T)$ for all $w \in W_K$. -/
theorem alternatingWeylNum_act {p q : ℕ}
    (L : HarishChandraParam p q)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (T : UnitaryTorusSlice p q) :
    alternatingWeylNum L (actTorusSlice w T) =
      (compactWeylSign w : ℂ) * alternatingWeylNum L T := by
  let term : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) → ℂ := fun u ↦
    (compactWeylSign u : ℂ) *
      Complex.exp (Complex.I * (torusPairing L (actTorusSlice u⁻¹ (actTorusSlice w T)) : ℂ))
  rw [alternatingWeylNum, alternatingWeylNum, Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft w) term).symm.trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hact : actTorusSlice (w * v)⁻¹ (actTorusSlice w T) = actTorusSlice v⁻¹ T := by
    rw [← (actTorusSlice_mul (w * v)⁻¹ w T).1, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  change (compactWeylSign (w * v) : ℂ) *
      Complex.exp (Complex.I * (torusPairing L (actTorusSlice (w * v)⁻¹ (actTorusSlice w T)) : ℂ)) =
    _
  rw [(compactWeylSign_mul w v).1, Int.cast_mul, hact]
  ring

/-- Vanishing of `alternatingWeylNum L T` when `L` lies on a compact singular root wall in
$\mathrm{U}(p)$ ($\lambda_i = \lambda_j$ for $i \neq j$). -/
theorem alternatingWeylNum_wall_compact {p q : ℕ}
    (L : HarishChandraParam p q) (T : UnitaryTorusSlice p q)
    {i j : Fin p} (hij : i ≠ j) (heq : L.compactHarish i = L.compactHarish j) :
    alternatingWeylNum L T = 0 := by
  rw [(alternatingWeylNum_factorization L T).1,
    blockWeylAlt_eq_zero_of_eq L.compactHarish T.compactAngles hij heq, zero_mul]

/-- Vanishing of `alternatingWeylNum L T` when `L` lies on a compact singular root wall in
$\mathrm{U}(q)$ ($\mu_a = \mu_b$ for $a \neq b$). -/
theorem alternatingWeylNum_wall_noncomp {p q : ℕ}
    (L : HarishChandraParam p q) (T : UnitaryTorusSlice p q)
    {a b : Fin q} (hab : a ≠ b) (heq : L.noncompactHarish a = L.noncompactHarish b) :
    alternatingWeylNum L T = 0 := by
  rw [(alternatingWeylNum_factorization L T).1,
    blockWeylAlt_eq_zero_of_eq L.noncompactHarish T.noncompactAngles hab heq, mul_zero]

/-- Denominator-cleared form of Harish-Chandra's discrete-series torus character on regular
compact Cartan elements: $\Theta_\Lambda(T) \, \Delta_G(T) = (-1)^{p q} N_\Lambda(T)$. -/
theorem harishChandraTorusChar_mul_denom {p q : ℕ}
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    harishChandraTorusChar L T * (weylTorusDenom T : ℂ) =
      (hcUnitarySign p q : ℂ) * alternatingWeylNum L T := by
  have hne : (weylTorusDenom T : ℂ) ≠ 0 := by exact_mod_cast hreg
  rw [harishChandraTorusChar]
  exact div_mul_cancel₀ ((hcUnitarySign p q : ℂ) * alternatingWeylNum L T) hne

/-- Vanishing of `harishChandraTorusChar L T` on any regular torus element whenever `L` lies on a
singular compact root wall in either $\mathrm{U}(p)$ or $\mathrm{U}(q)$. -/
theorem harishChandraTorusChar_wall_zero {p q : ℕ}
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T)
    (hwall : (∃ i j : Fin p, i ≠ j ∧ L.compactHarish i = L.compactHarish j) ∨
      (∃ a b : Fin q, a ≠ b ∧ L.noncompactHarish a = L.noncompactHarish b)) :
    harishChandraTorusChar L T = 0 := by
  have hden : (weylTorusDenom T : ℂ) ≠ 0 := by exact_mod_cast hreg
  have hmul : harishChandraTorusChar L T * (weylTorusDenom T : ℂ) = 0 := by
    rw [harishChandraTorusChar_mul_denom L hreg]
    rcases hwall with ⟨i, j, hij, heq⟩ | ⟨a, b, hab, heq⟩
    · rw [alternatingWeylNum_wall_compact L T hij heq, mul_zero]
    · rw [alternatingWeylNum_wall_noncomp L T hab heq, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_right hden

/-- Harish-Chandra's $W_K$-invariance theorem on $T^{\mathrm{reg}}$: the discrete-series torus
character $\Theta_\Lambda$ is invariant under $W_K = \mathfrak{S}_p \times \mathfrak{S}_q$, since
the two $\varepsilon_K(w)$ signs in numerator and denominator cancel. -/
theorem harishChandraTorusChar_act {p q : ℕ}
    (L : HarishChandraParam p q)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    harishChandraTorusChar L (actTorusSlice w T) = harishChandraTorusChar L T := by
  have hreg_w : IsRegularTorus (actTorusSlice w T) := (isRegularTorus_act_iff w T).mpr hreg
  have hden_w : (weylTorusDenom (actTorusSlice w T) : ℂ) ≠ 0 := by exact_mod_cast hreg_w
  refine mul_right_cancel₀ hden_w ?_
  rw [harishChandraTorusChar_mul_denom L hreg_w, alternatingWeylNum_act, weylTorusDenom_act,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  calc
    (hcUnitarySign p q : ℂ) * ((compactWeylSign w : ℂ) * alternatingWeylNum L T)
        = (compactWeylSign w : ℂ) * ((hcUnitarySign p q : ℂ) * alternatingWeylNum L T) := by ring
    _ = (compactWeylSign w : ℂ) * (harishChandraTorusChar L T * (weylTorusDenom T : ℂ)) := by
          rw [← harishChandraTorusChar_mul_denom L hreg]
    _ = harishChandraTorusChar L T * ((compactWeylSign w : ℂ) * (weylTorusDenom T : ℂ)) := by ring

/-- Cauchy–Weyl determinantal expression for Harish-Chandra's discrete-series torus character on
$T^{\mathrm{reg}}$. -/
theorem harishChandraTorusChar_eq_det {p q : ℕ}
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    harishChandraTorusChar L T * (weylTorusDenom T : ℂ) =
      (hcUnitarySign p q : ℂ) *
        ((weylExpMatrix L.compactHarish T.compactAngles).det *
          (weylExpMatrix L.noncompactHarish T.noncompactAngles).det) := by
  rw [harishChandraTorusChar_mul_denom L hreg, (alternatingWeylNum_factorization L T).2]

/-- Harish-Chandra's uniform numerator bound on $T^{\mathrm{reg}}$:
$\|\Theta_\Lambda(T) \, \Delta_G(T)\| \le |W_K| = p! \, q!$ and
$\|\Theta_\Lambda(T)\| \le p! \, q! / |\Delta_G(T)|$. -/
theorem norm_harishChandraTorusChar_le {p q : ℕ}
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    ‖alternatingWeylNum L T‖ ≤ (p.factorial * q.factorial : ℝ) ∧
      ‖harishChandraTorusChar L T * (weylTorusDenom T : ℂ)‖ ≤
        (p.factorial * q.factorial : ℝ) ∧
      ‖harishChandraTorusChar L T‖ ≤
        (p.factorial * q.factorial : ℝ) / |weylTorusDenom T| := by
  have hnum : ‖alternatingWeylNum L T‖ ≤ (p.factorial * q.factorial : ℝ) := by
    rw [alternatingWeylNum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))),
        ‖(compactWeylSign w : ℂ) *
          Complex.exp (Complex.I * (torusPairing L (actTorusSlice w⁻¹ T) : ℂ))‖ ≤ (1 : ℝ) := by
      intro w _
      rw [norm_mul]
      have h1 : ‖(compactWeylSign w : ℂ)‖ = 1 := by
        have hsq := (compactWeylSign_complex_sq w).1
        have hnorm_sq : ‖(compactWeylSign w : ℂ)‖ ^ 2 = 1 := by
          rw [← norm_pow, hsq, norm_one]
        nlinarith [norm_nonneg (compactWeylSign w : ℂ)]
      have h2 : ‖Complex.exp (Complex.I * (torusPairing L (actTorusSlice w⁻¹ T) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [h1, h2, mul_one]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have hsign_norm : ‖(hcUnitarySign p q : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith [hcUnitarySign_sq p q, abs_nonneg (hcUnitarySign p q), sq_abs (hcUnitarySign p q)]
  have hprod : ‖harishChandraTorusChar L T * (weylTorusDenom T : ℂ)‖ ≤
      (p.factorial * q.factorial : ℝ) := by
    rw [harishChandraTorusChar_mul_denom L hreg, norm_mul, hsign_norm, one_mul]
    exact hnum
  refine ⟨hnum, hprod, ?_⟩
  rw [harishChandraTorusChar, norm_div, norm_mul, hsign_norm, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right hnum (le_of_lt (abs_pos.mpr hreg))

/-- Compact-group $q = 0$ reduction: `harishChandraTorusChar L T` simplifies to Weyl's compact
character ratio `alternatingWeylNum L T / compactWeylDenom T`. -/
theorem harishChandraTorusChar_zero_right {p q : ℕ} (hq : q = 0)
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    harishChandraTorusChar L T = alternatingWeylNum L T / (compactWeylDenom T : ℂ) := by
  have hden : (compactWeylDenom T : ℂ) ≠ 0 := by
    rw [← (weylTorusDenom_eq_compact_of_zero hq T).2]
    exact_mod_cast hreg
  have hsign : hcUnitarySign p q = 1 := by rw [hq, hcUnitarySign_zero_right]
  refine mul_right_cancel₀ hden ?_
  have hmul := harishChandraTorusChar_mul_denom L hreg
  rw [(weylTorusDenom_eq_compact_of_zero hq T).2, hsign, Complex.ofReal_one, one_mul] at hmul
  rw [hmul, div_mul_cancel₀ _ hden]

/-- Complex conjugation symmetry of `harishChandraTorusChar` under parameter negation
`L ↦ negHCParam L`. -/
theorem harishChandraTorusChar_neg_param {p q : ℕ}
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    harishChandraTorusChar (negHCParam L) T =
      starRingEnd ℂ (harishChandraTorusChar L T) := by
  have hden : (weylTorusDenom T : ℂ) ≠ 0 := by exact_mod_cast hreg
  have hnum : alternatingWeylNum (negHCParam L) T =
      starRingEnd ℂ (alternatingWeylNum L T) := by
    rw [alternatingWeylNum, alternatingWeylNum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul, map_intCast, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, (torusPairing_symmetries L 1 (actTorusSlice w⁻¹ T)).2.1,
      Complex.ofReal_neg, mul_neg, neg_mul]
  refine mul_right_cancel₀ hden ?_
  rw [harishChandraTorusChar_mul_denom (negHCParam L) hreg, hnum]
  have hconj := congrArg (starRingEnd ℂ) (harishChandraTorusChar_mul_denom L hreg)
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at hconj
  exact hconj.symm

/-- Parity-twisted conjugation symmetry of `harishChandraTorusChar` under torus inversion
`T ↦ negTorusSlice T`. -/
theorem harishChandraTorusChar_neg_slice {p q : ℕ}
    (L : HarishChandraParam p q) {T : UnitaryTorusSlice p q} (hreg : IsRegularTorus T) :
    harishChandraTorusChar L (negTorusSlice T) =
      ((-1 : ℂ) ^ ((orderedPairs p).card + (orderedPairs q).card + p * q)) *
        starRingEnd ℂ (harishChandraTorusChar L T) := by
  have hreg_n : IsRegularTorus (negTorusSlice T) := (weylTorusDenom_neg T).2.mpr hreg
  have hden_n : (weylTorusDenom (negTorusSlice T) : ℂ) ≠ 0 := by exact_mod_cast hreg_n
  have hnum : alternatingWeylNum L (negTorusSlice T) =
      starRingEnd ℂ (alternatingWeylNum L T) := by
    rw [alternatingWeylNum, alternatingWeylNum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcomm : actTorusSlice w⁻¹ (negTorusSlice T) = negTorusSlice (actTorusSlice w⁻¹ T) := rfl
    rw [hcomm, map_mul, map_intCast, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, (torusPairing_symmetries L 1 (actTorusSlice w⁻¹ T)).2.2,
      Complex.ofReal_neg, mul_neg, neg_mul]
  let m : ℕ := (orderedPairs p).card + (orderedPairs q).card + p * q
  have hpm_sq : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  refine mul_right_cancel₀ hden_n ?_
  rw [harishChandraTorusChar_mul_denom L hreg_n, hnum, (weylTorusDenom_neg T).1]
  have hconj := congrArg (starRingEnd ℂ) (harishChandraTorusChar_mul_denom L hreg)
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at hconj
  change (hcUnitarySign p q : ℂ) * (starRingEnd ℂ) (alternatingWeylNum L T) =
    ((-1 : ℂ) ^ m * (starRingEnd ℂ) (harishChandraTorusChar L T)) *
      ((((-1 : ℝ) ^ m * weylTorusDenom T : ℝ) : ℂ))
  push_cast
  calc
    (hcUnitarySign p q : ℂ) * (starRingEnd ℂ) (alternatingWeylNum L T)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            ((starRingEnd ℂ) (harishChandraTorusChar L T) * (weylTorusDenom T : ℂ)) := by
          rw [hpm_sq, one_mul, hconj]
    _ = ((-1 : ℂ) ^ m * (starRingEnd ℂ) (harishChandraTorusChar L T)) *
          ((-1 : ℂ) ^ m * (weylTorusDenom T : ℂ)) := by ring

/-! ### 4. Closed Ground Producers, Exact $\mathrm{U}(2, 2)$ Evaluation, and Sharpness -/

private lemma two_mul_sin_half_sub_ne_zero {x y : ℝ}
    (hx0 : 0 ≤ x) (hx2 : x < 2 * Real.pi)
    (hy0 : 0 ≤ y) (hy2 : y < 2 * Real.pi) (hxy : x ≠ y) :
    2 * Real.sin ((x - y) / 2) ≠ 0 := by
  refine mul_ne_zero two_ne_zero ?_
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hsin : 0 < Real.sin ((y - x) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : (x - y) / 2 = -((y - x) / 2) := by ring
    rw [hneg, Real.sin_neg]
    linarith
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private lemma isRegularTorus_of_affine_blocks {p q : ℕ} (T : UnitaryTorusSlice p q)
    (c₁ d₁ c₂ d₂ : ℝ) (hcd : ∀ i : Fin p, T.compactAngles i = c₁ + ((i : ℕ) : ℝ) * d₁)
    (hncd : ∀ a : Fin q, T.noncompactAngles a = c₂ + ((a : ℕ) : ℝ) * d₂)
    (hc1 : 0 ≤ c₁) (hd1 : 0 < d₁) (hc2_nn : 0 ≤ c₂) (hd2 : 0 < d₂)
    (hgap : ∀ i : Fin p, c₁ + ((i : ℕ) : ℝ) * d₁ < c₂)
    (htop : ∀ a : Fin q, c₂ + ((a : ℕ) : ℝ) * d₂ < 2 * Real.pi)
    (hc2_lt : c₂ < 2 * Real.pi) :
    IsRegularTorus T := by
  have hc_bdd : ∀ i : Fin p, 0 ≤ T.compactAngles i ∧ T.compactAngles i < c₂ := fun i ↦ by
    rw [hcd i]
    exact ⟨add_nonneg hc1 (mul_nonneg (Nat.cast_nonneg i) (le_of_lt hd1)), hgap i⟩
  have hnc_bdd : ∀ a : Fin q, c₂ ≤ T.noncompactAngles a ∧ T.noncompactAngles a < 2 * Real.pi :=
    fun a ↦ by
      rw [hncd a]
      exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg a) (le_of_lt hd2)), htop a⟩
  rw [isRegularTorus_iff_factors, compactWeylDenom_orderedPairs T, noncompactWeylDenom]
  refine ⟨mul_ne_zero ?_ ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro ij hij
    have hij_r : ((ij.1 : ℕ) : ℝ) < ((ij.2 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hij).2
    exact two_mul_sin_half_sub_ne_zero (hc_bdd ij.1).1 ((hc_bdd ij.1).2.trans hc2_lt)
      (hc_bdd ij.2).1 ((hc_bdd ij.2).2.trans hc2_lt) (fun h ↦ by
        rw [hcd ij.1, hcd ij.2] at h
        nlinarith)
  · rw [Finset.prod_ne_zero_iff]
    intro ab hab
    have hab_r : ((ab.1 : ℕ) : ℝ) < ((ab.2 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hab).2
    exact two_mul_sin_half_sub_ne_zero (hc2_nn.trans (hnc_bdd ab.1).1) (hnc_bdd ab.1).2
      (hc2_nn.trans (hnc_bdd ab.2).1) (hnc_bdd ab.2).2 (fun h ↦ by
        rw [hncd ab.1, hncd ab.2] at h
        nlinarith)
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro a _
    exact two_mul_sin_half_sub_ne_zero (hc_bdd i).1 ((hc_bdd i).2.trans hc2_lt)
      (hc2_nn.trans (hnc_bdd a).1) (hnc_bdd a).2
      (ne_of_lt ((hc_bdd i).2.trans_le (hnc_bdd a).1))

/-- Closed ground torus slice of $\mathrm{U}(2, 2)$ with compact angles $(0, \pi)$,
noncompact-block angles $(\pi/2, 3\pi/2)$, $\dim_{\mathbb{R}} \mathfrak{k} = 8$, and
$\dim_{\mathbb{R}} \mathfrak{p} = 8$. -/
noncomputable def torusSliceU22 : UnitaryTorusSlice 2 2 where
  compactAngles i := ((i : ℕ) : ℝ) * Real.pi
  noncompactAngles a := Real.pi / 2 + ((a : ℕ) : ℝ) * Real.pi
  compactDim := 8
  noncompactDim := 8

/-- Closed ground torus slice of $\mathrm{U}(3, 2)$ with angles $(0, \pi/3, 2\pi/3)$ and
$(\pi, 4\pi/3)$. -/
noncomputable def torusSliceU32 : UnitaryTorusSlice 3 2 :=
  ⟨fun i ↦ ((i : ℕ) : ℝ) * (Real.pi / 3), fun a ↦ Real.pi + ((a : ℕ) : ℝ) * (Real.pi / 3), 13, 12⟩

/-- Closed ground torus slice of $\mathrm{U}(2, 3)$ with angles $(\pi/6, 2\pi/3)$ and
$(5\pi/6, 7\pi/6, 3\pi/2)$. -/
noncomputable def torusSliceU23 : UnitaryTorusSlice 2 3 :=
  ⟨fun i ↦ Real.pi / 6 + ((i : ℕ) : ℝ) * (Real.pi / 2),
    fun a ↦ 5 * Real.pi / 6 + ((a : ℕ) : ℝ) * (Real.pi / 3), 13, 12⟩

/-- Closed ground regular Harish-Chandra parameter $((3, 0), (2, 1))$ for $\mathrm{U}(2, 2)$. -/
def hcParamU22 : HarishChandraParam 2 2 := ⟨fun i ↦ 3 - 3 * (i : ℤ), fun a ↦ 2 - (a : ℤ), 14⟩

/-- Closed ground regular Harish-Chandra parameter $((5, 3, 1), (4, 2))$ for $\mathrm{U}(3, 2)$. -/
def hcParamU32 : HarishChandraParam 3 2 := ⟨fun i ↦ 5 - 2 * (i : ℤ), fun a ↦ 4 - 2 * (a : ℤ), 55⟩

/-- Closed ground regular Harish-Chandra parameter $((6, 3), (5, 2, -1))$ for $\mathrm{U}(2, 3)$. -/
def hcParamU23 : HarishChandraParam 2 3 := ⟨fun i ↦ 6 - 3 * (i : ℤ), fun a ↦ 5 - 3 * (a : ℤ), 75⟩

/-- Closed singular compact-wall parameter $((4, 1, 1), (3, 2))$ for $\mathrm{U}(3, 2)$. -/
def singularHCParamU32 : HarishChandraParam 3 2 :=
  ⟨![4, 1, 1], ![3, 2], 31⟩

/-- Signature admissibility of `torusSliceU22`. -/
theorem torusSliceU22_adm : IsUnitaryTorusSlice torusSliceU22 := by
  simp [IsUnitaryTorusSlice, torusSliceU22]

/-- Signature admissibility of `torusSliceU32` and `torusSliceU23`. -/
theorem torusSliceU32_u23_adm :
    IsUnitaryTorusSlice torusSliceU32 ∧ IsUnitaryTorusSlice torusSliceU23 :=
  ⟨by simp [IsUnitaryTorusSlice, torusSliceU32], by simp [IsUnitaryTorusSlice, torusSliceU23]⟩

/-- Ground rank and Harish-Chandra sign evaluations across $(2, 2)$, $(3, 2)$, and $(3, 3)$. -/
theorem ground_ranks_and_signs :
    unitarySplitRank 3 2 = 2 ∧ unitaryTotalRank 3 2 = 5 ∧
      hcUnitarySign 2 2 = 1 ∧ hcUnitarySign 3 3 = -1 :=
  ⟨by decide, by decide, by norm_num [hcUnitarySign], by norm_num [hcUnitarySign]⟩

/-- Exact closed Weyl denominator evaluations on `torusSliceU22`:
$\Delta_K = 4$, $\Delta_{\mathfrak{p}} = -4$, and $\Delta_G = -16$. -/
theorem weylTorusDenom_torusSliceU22 :
    compactWeylDenom torusSliceU22 = 4 ∧
      noncompactWeylDenom torusSliceU22 = -4 ∧
      weylTorusDenom torusSliceU22 = -16 := by
  have hord2 : orderedPairs 2 = {(0, 1)} := by decide
  have hc : compactWeylDenom torusSliceU22 = 4 := by
    rw [compactWeylDenom_orderedPairs torusSliceU22, hord2, Finset.prod_singleton,
      Finset.prod_singleton]
    simp only [torusSliceU22, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul,
      one_mul, add_zero]
    have h1 : (0 - Real.pi) / 2 = -(Real.pi / 2) := by ring
    have h2 : (Real.pi / 2 - (Real.pi / 2 + Real.pi)) / 2 = -(Real.pi / 2) := by ring
    rw [h1, h2, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hnc : noncompactWeylDenom torusSliceU22 = -4 := by
    rw [noncompactWeylDenom, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [torusSliceU22, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul,
      one_mul, add_zero]
    have ha1 : (0 - Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
    have ha2 : (0 - (Real.pi / 2 + Real.pi)) / 2 = -(Real.pi - Real.pi / 4) := by ring
    have ha3 : (Real.pi - Real.pi / 2) / 2 = Real.pi / 4 := by ring
    have ha4 : (Real.pi - (Real.pi / 2 + Real.pi)) / 2 = -(Real.pi / 4) := by ring
    rw [ha1, ha2, ha3, ha4, Real.sin_neg, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_four]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hc, hnc, ?_⟩
  rw [weylTorusDenom, hc, hnc]
  norm_num

/-- Regularity of the closed ground torus slice `torusSliceU22`. -/
theorem torusSliceU22_reg : IsRegularTorus torusSliceU22 := by
  rw [IsRegularTorus, weylTorusDenom_torusSliceU22.2.2]
  norm_num

/-- Regularity of the closed ground torus slices `torusSliceU32` and `torusSliceU23`. -/
theorem torusSliceU32_u23_reg :
    IsRegularTorus torusSliceU32 ∧ IsRegularTorus torusSliceU23 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · refine isRegularTorus_of_affine_blocks torusSliceU32 0 (Real.pi / 3) Real.pi (Real.pi / 3)
      (fun i ↦ by simp [torusSliceU32]) (fun _ ↦ rfl) le_rfl (by linarith) (by linarith)
      (by linarith) ?_ ?_ (by linarith)
    · intro i
      have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      nlinarith
    · intro a
      have ha : ((a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
      nlinarith
  · refine isRegularTorus_of_affine_blocks torusSliceU23 (Real.pi / 6) (Real.pi / 2)
      (5 * Real.pi / 6) (Real.pi / 3) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by linarith)
    · intro i
      have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      nlinarith
    · intro a
      have ha : ((a : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
      nlinarith

/-- Chamber regularity of the closed ground parameter `hcParamU22`. -/
theorem hcParamU22_reg : IsRegularHCParam hcParamU22 := by
  refine ⟨fun i j hij ↦ ?_, fun a b hab ↦ ?_, fun i a ↦ ?_, by decide⟩
  · have h : (i : ℕ) < (j : ℕ) := hij
    simp only [hcParamU22]
    omega
  · have h : (a : ℕ) < (b : ℕ) := hab
    simp only [hcParamU22]
    omega
  · have hi := i.isLt
    have ha := a.isLt
    simp only [hcParamU22]
    omega

/-- Chamber regularity of the closed ground parameters `hcParamU32` and `hcParamU23`. -/
theorem hcParamU32_u23_reg :
    IsRegularHCParam hcParamU32 ∧ IsRegularHCParam hcParamU23 := by
  refine ⟨⟨fun i j hij ↦ ?_, fun a b hab ↦ ?_, fun i a ↦ ?_, by decide⟩,
    ⟨fun i j hij ↦ ?_, fun a b hab ↦ ?_, fun i a ↦ ?_, by decide⟩⟩
  · have h : (i : ℕ) < (j : ℕ) := hij
    simp only [hcParamU32]
    omega
  · have h : (a : ℕ) < (b : ℕ) := hab
    simp only [hcParamU32]
    omega
  · have hi := i.isLt
    have ha := a.isLt
    simp only [hcParamU32]
    omega
  · have h : (i : ℕ) < (j : ℕ) := hij
    simp only [hcParamU23]
    omega
  · have h : (a : ℕ) < (b : ℕ) := hab
    simp only [hcParamU23]
    omega
  · have hi := i.isLt
    have ha := a.isLt
    simp only [hcParamU23]
    omega

private lemma weylExpMatrix_apply_eq {n : ℕ} (nu : Fin n → ℤ) (psi : Fin n → ℝ)
    (j k : Fin n) {z : ℂ} (hz : ((nu j : ℝ) * psi k : ℂ) * Complex.I = z) :
    weylExpMatrix nu psi j k = Complex.exp z := by
  rw [weylExpMatrix, Matrix.of_apply]
  congr 1
  rw [← hz]
  push_cast
  ring

/-- Exact closed evaluations of `alternatingWeylNum` and `harishChandraTorusChar` on the ground
pair `(hcParamU22, torusSliceU22)`: $N_\Lambda(T) = 4 i$ and $\Theta_\Lambda(T) = -i / 4$. -/
theorem harishChandraTorusChar_u22 :
    alternatingWeylNum hcParamU22 torusSliceU22 = 4 * Complex.I ∧
      harishChandraTorusChar hcParamU22 torusSliceU22 = -(Complex.I / 4) := by
  let M₁ := weylExpMatrix hcParamU22.compactHarish torusSliceU22.compactAngles
  let M₂ := weylExpMatrix hcParamU22.noncompactHarish torusSliceU22.noncompactAngles
  have hc00 : M₁ 0 0 = 1 := by simp [M₁, weylExpMatrix, hcParamU22, torusSliceU22]
  have hc10 : M₁ 1 0 = 1 := by simp [M₁, weylExpMatrix, hcParamU22, torusSliceU22]
  have hc11 : M₁ 1 1 = 1 := by
    refine (weylExpMatrix_apply_eq _ _ 1 1 (z := 0) ?_).trans Complex.exp_zero
    simp [hcParamU22, torusSliceU22]
  have hc01 : M₁ 0 1 = -1 := by
    dsimp only [M₁]
    rw [weylExpMatrix_apply_eq _ _ 0 1 (z := (2 * Real.pi : ℂ) * Complex.I + Real.pi * Complex.I),
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    simp only [hcParamU22, torusSliceU22, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    ring
  have hnc00 : M₂ 0 0 = -1 := by
    dsimp only [M₂]
    rw [weylExpMatrix_apply_eq _ _ 0 0 (z := Real.pi * Complex.I), Complex.exp_pi_mul_I]
    simp only [hcParamU22, torusSliceU22, Fin.val_zero, Nat.cast_zero]
    push_cast
    ring
  have hnc01 : M₂ 0 1 = -1 := by
    dsimp only [M₂]
    rw [weylExpMatrix_apply_eq _ _ 0 1 (z := (2 * Real.pi : ℂ) * Complex.I + Real.pi * Complex.I),
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    simp only [hcParamU22, torusSliceU22, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    ring
  have hnc10 : M₂ 1 0 = Complex.I := by
    dsimp only [M₂]
    rw [weylExpMatrix_apply_eq _ _ 1 0 (z := (Real.pi / 2 : ℂ) * Complex.I),
      Complex.exp_pi_div_two_mul_I]
    simp [hcParamU22, torusSliceU22]
  have hnc11 : M₂ 1 1 = -Complex.I := by
    dsimp only [M₂]
    rw [weylExpMatrix_apply_eq _ _ 1 1 (z := Real.pi * Complex.I + (Real.pi / 2 : ℂ) * Complex.I),
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    · ring
    · simp only [hcParamU22, torusSliceU22, Fin.val_one, Nat.cast_one]
      push_cast
      ring
  have hnum : alternatingWeylNum hcParamU22 torusSliceU22 = 4 * Complex.I := by
    rw [(alternatingWeylNum_factorization hcParamU22 torusSliceU22).2]
    change M₁.det * M₂.det = 4 * Complex.I
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hc00, hc01, hc10, hc11, hnc00, hnc01, hnc10, hnc11]
    ring
  refine ⟨hnum, ?_⟩
  rw [harishChandraTorusChar, hnum, ground_ranks_and_signs.2.2.1,
    weylTorusDenom_torusSliceU22.2.2]
  push_cast
  ring

/-- The singular compact-wall parameter `singularHCParamU32` violates `IsRegularHCParam`. -/
theorem singularHCParamU32_not_reg : ¬ IsRegularHCParam singularHCParamU32 := by
  intro hreg
  have hlt : singularHCParamU32.compactHarish 2 < singularHCParamU32.compactHarish 1 :=
    hreg.1 (by decide : (1 : Fin 3) < 2)
  simp [singularHCParamU32] at hlt

/-- Compact-wall vanishing sharpness for Harish-Chandra's discrete-series character formula:
at the regular torus element `torusSliceU22`, the chamber-regular parameter `hcParamU22` gives a
nonzero character value, whereas at the regular torus element `torusSliceU32`, the compact-wall
parameter `singularHCParamU32` gives zero. -/
theorem harishChandra_wall_sharpness :
    IsRegularTorus torusSliceU22 ∧
      IsRegularHCParam hcParamU22 ∧
      harishChandraTorusChar hcParamU22 torusSliceU22 ≠ 0 ∧
      harishChandraTorusChar singularHCParamU32 torusSliceU32 = 0 := by
  refine ⟨torusSliceU22_reg, hcParamU22_reg, ?_, ?_⟩
  · rw [harishChandraTorusChar_u22.2]
    intro hz
    have him := congrArg Complex.im hz
    simp at him
  · refine harishChandraTorusChar_wall_zero singularHCParamU32 torusSliceU32_u23_reg.1 (Or.inl ?_)
    exact ⟨1, 2, by decide, rfl⟩

end RepresentationTheory.RealReductive.CompactTorusCharacter

end
