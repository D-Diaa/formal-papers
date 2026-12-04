module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Combinatorics.Additive.SpectralSet.Defs
public import PaperLib.Combinatorics.IntegerTiling.Basic

import PaperLib.GroupTheory.FiniteAbelian.CyclicSubgroupProduct
import PaperLib.RingTheory.RootsOfUnity.VanishingSum

/-!
# Cyclic Spectral Pairs, Unitary Fourier Submatrices, and Cyclotomic Divisibility

This module develops the harmonic, matrix-theoretic, and cyclotomic theory of spectral sets on
finite cyclic groups $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`, `[NeZero N]`):

1. **Pontryagin self-duality and cyclic spectral pairs**: `PaperLib.ZMod.IsCyclicSpectrum` encodes
   self-dual cyclic spectral pairs $(A, \Lambda)$ in $\mathbb{Z}/N\mathbb{Z}$ via the canonical
   standard additive character `ZMod.stdAddChar` ($\zeta_N^x = e^{2\pi i x / N}$), bridged to
   `PaperLib.AddCommGroup.IsCharSpectrum` and `PaperLib.AddCommGroup.IsSpectralSet` along
   `ZMod.stdAddCharEquiv` (`PaperLib.ZMod.isCyclicSpectrum_iff_isCharSpectrum`,
   `PaperLib.ZMod.isSpectralSet_iff_exists_isCyclicSpectrum`).
2. **Unitary Fourier submatrix characterization and symmetry**: `PaperLib.ZMod.fourierSubmatrix`
   constructs the $|\Lambda| \times |A|$ submatrix
   $(\zeta_N^{\lambda a})_{\lambda \in \Lambda, a \in A}$ and establishes the four-way equivalence
   `PaperLib.ZMod.isCyclicSpectrum_tfae` between `PaperLib.ZMod.IsCyclicSpectrum A Λ`, row
   orthogonality $M M^* = |A| I_\Lambda$, column orthogonality $M^* M = |A| I_A$, and the dual
   condition `PaperLib.ZMod.IsCyclicSpectrum Λ A`, yielding unconditional symmetry
   `PaperLib.ZMod.IsCyclicSpectrum.symm` and `PaperLib.ZMod.isCyclicSpectrum_comm`.
3. **Additive order and cyclotomic divisibility**: `PaperLib.ZMod.isPrimitiveRoot_stdAddChar` and
   `PaperLib.ZMod.isPrimitiveRoot_stdAddChar_div_gcd` show that $\zeta_N^d$ is a primitive
   $\mathrm{addOrderOf}(d)$-th root of unity in $\mathbb{C}$ with
   $\mathrm{addOrderOf}(d) = N / \gcd(N, \mathrm{val}(d))$, identifying vanishing character sums of
   integer weights and finite subsets with cyclotomic divisibility in $\mathbb{Z}[X]$
   (`PaperLib.ZMod.sum_mul_stdAddChar_eq_zero_iff_cyclotomic_dvd`,
   `PaperLib.ZMod.sum_stdAddChar_eq_zero_tfae`,
   `PaperLib.ZMod.isCyclicSpectrum_iff_cyclotomic_dvd`).
4. **Prime-power cardinality divisibility and prime coset equidistribution**: divisibility of
   `ZMod.maskPoly` or `ZMod.setMaskPoly` by $\Phi_{p^\alpha}(X)$ ($\alpha \ge 1$) forces $p$ to
   divide the total weight or set cardinality
   (`PaperLib.ZMod.prime_dvd_card_of_cyclotomic_prime_pow_dvd`), and for $p \mid N$, divisibility
   by $\Phi_p(X)$ is equivalent to uniform intersection cardinality
   $|A \cap (x + p\mathbb{Z}/N\mathbb{Z})| = |A| / p$ across all $p$-grids `ZMod.grid x p`
   (`PaperLib.ZMod.cyclotomic_prime_dvd_setMaskPoly_iff_card_inter_grid`,
   `PaperLib.ZMod.card_inter_grid_eq_div_of_cyclotomic_prime_dvd`).

## Main declarations

* `PaperLib.ZMod.stdAddCharEquiv_eq_mulShift`, `PaperLib.ZMod.stdAddCharEquiv_apply_mul`:
  `AddChar.mulShift` and symmetric bilinear evaluation laws for `ZMod.stdAddCharEquiv` and
  `ZMod.stdAddChar`.
* `PaperLib.ZMod.IsCyclicSpectrum`, `PaperLib.ZMod.isCyclicSpectrum_iff_isCharSpectrum`,
  `PaperLib.ZMod.isSpectralSet_iff_exists_isCyclicSpectrum`: self-dual cyclic spectral pairs on
  `ZMod N` and equivalence with character spectra under Pontryagin self-duality.
* `PaperLib.ZMod.fourierSubmatrix`, `PaperLib.ZMod.isCyclicSpectrum_tfae`,
  `PaperLib.ZMod.IsCyclicSpectrum.symm`, `PaperLib.ZMod.isCyclicSpectrum_comm`: Fourier submatrices,
  unitary row/column orthogonality equivalence, and symmetry of cyclic spectral pairs.
* `PaperLib.ZMod.isPrimitiveRoot_stdAddChar`, `PaperLib.ZMod.isPrimitiveRoot_stdAddChar_div_gcd`,
  `PaperLib.ZMod.sum_mul_stdAddChar_eq_aeval_maskPoly`,
  `PaperLib.ZMod.sum_mul_stdAddChar_eq_zero_iff_cyclotomic_dvd`,
  `PaperLib.ZMod.sum_stdAddChar_eq_aeval_setMaskPoly`,
  `PaperLib.ZMod.sum_stdAddChar_eq_zero_tfae`,
  `PaperLib.ZMod.sum_stdAddChar_eq_zero_iff_cyclotomic_dvd`,
  `PaperLib.ZMod.isCyclicSpectrum_iff_cyclotomic_dvd`,
  `PaperLib.ZMod.isCyclicSpectrum_iff_cyclotomic_dvd_right`: primitive-root order of
  `ZMod.stdAddChar d` and cyclotomic polynomial characterizations of vanishing exponential sums and
  cyclic spectra.
* `PaperLib.ZMod.prime_dvd_sum_of_cyclotomic_prime_pow_dvd_maskPoly`,
  `PaperLib.ZMod.prime_dvd_card_of_cyclotomic_prime_pow_dvd`,
  `PaperLib.ZMod.prime_dvd_card_of_cyclotomic_prime_dvd`,
  `PaperLib.ZMod.cyclotomic_prime_dvd_setMaskPoly_iff_mul_card_inter_grid`,
  `PaperLib.ZMod.cyclotomic_prime_dvd_setMaskPoly_iff_card_inter_grid`,
  `PaperLib.ZMod.card_inter_grid_eq_div_of_cyclotomic_prime_dvd`: prime-power cardinality
  divisibility and prime coset equidistribution on `ZMod.grid x p`.
-/

public section

namespace PaperLib

open scoped BigOperators Pointwise

namespace ZMod

open _root_.ZMod

/-! ### Pontryagin Self-Duality, Cyclic Spectral Pairs, and Unitary Fourier Submatrices -/

section CyclicSpectrum

/-- On `ZMod N` (`[NeZero N]`), the canonical Pontryagin self-duality isomorphism
`ZMod.stdAddCharEquiv N` sends each frequency `l` to `(ZMod.stdAddChar (N := N)).mulShift l`. -/
theorem stdAddCharEquiv_eq_mulShift (N : ℕ) [NeZero N] (l : ZMod N) :
    stdAddCharEquiv N l = (ZMod.stdAddChar (N := N)).mulShift l := by
  ext x
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, AddChar.mulShift_apply, mul_comm]

/-- Symmetric bilinear evaluation of `ZMod.stdAddCharEquiv N`:
`(stdAddCharEquiv N l) x = ZMod.stdAddChar (l * x)`. -/
theorem stdAddCharEquiv_apply_mul (N : ℕ) [NeZero N] (l x : ZMod N) :
    stdAddCharEquiv N l x = ZMod.stdAddChar (l * x) := by
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, mul_comm]

variable {N : ℕ} [NeZero N]

private lemma star_stdAddChar (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.star_apply_eq_neg_apply, AddChar.neg_apply]

/-- A pair $(A, \Lambda)$ of subsets $A, \Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$ (`[NeZero N]`)
is a **(self-dual) cyclic spectral pair** (and $\Lambda$ is a **cyclic spectrum** of $A$) if $A$ is
nonempty, $|A| = |\Lambda|$, and $\sum_{a \in A} \zeta_N^{(\lambda - \lambda') a} = 0$ for all
distinct $\lambda, \lambda' \in \Lambda$. -/
@[expose] def IsCyclicSpectrum (A Λ : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = Λ.card ∧
    ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ a ∈ A, ZMod.stdAddChar ((l - l') * a) = 0

theorem isCyclicSpectrum_def (A Λ : Finset (ZMod N)) :
    IsCyclicSpectrum A Λ =
      (A.Nonempty ∧ A.card = Λ.card ∧
        ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ a ∈ A, ZMod.stdAddChar ((l - l') * a) = 0) :=
  rfl

@[grind =]
theorem isCyclicSpectrum_iff {A Λ : Finset (ZMod N)} :
    IsCyclicSpectrum A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ a ∈ A, ZMod.stdAddChar ((l - l') * a) = 0 :=
  Iff.rfl

@[simp]
theorem not_isCyclicSpectrum_empty_left (Λ : Finset (ZMod N)) :
    ¬ IsCyclicSpectrum ∅ Λ := by
  rintro ⟨hne, -⟩
  exact Finset.not_nonempty_empty hne

@[simp]
theorem not_isCyclicSpectrum_empty_right (A : Finset (ZMod N)) :
    ¬ IsCyclicSpectrum A ∅ := by
  rintro ⟨hne, hcard, -⟩
  exact hne.ne_empty (Finset.card_eq_zero.mp hcard)

/-- If `IsCyclicSpectrum A Λ`, then the spatial subset $A$ is nonempty. -/
theorem IsCyclicSpectrum.nonempty_left {A Λ : Finset (ZMod N)} (h : IsCyclicSpectrum A Λ) :
    A.Nonempty :=
  h.1

/-- If `IsCyclicSpectrum A Λ`, then $|A| = |\Lambda|$. -/
theorem IsCyclicSpectrum.card_eq {A Λ : Finset (ZMod N)} (h : IsCyclicSpectrum A Λ) :
    A.card = Λ.card :=
  h.2.1

/-- If `IsCyclicSpectrum A Λ`, then the frequency subset $\Lambda$ is nonempty. -/
theorem IsCyclicSpectrum.nonempty_right {A Λ : Finset (ZMod N)} (h : IsCyclicSpectrum A Λ) :
    Λ.Nonempty :=
  Finset.card_pos.mp (h.card_eq ▸ h.nonempty_left.card_pos)

/-- Exponential-sum orthogonality for distinct frequencies in a cyclic spectrum: for
$l, l' \in \Lambda$ with $l \ne l'$, $\sum_{a \in A} \zeta_N^{(l - l') a} = 0$. -/
theorem IsCyclicSpectrum.sum_stdAddChar_sub_mul_eq_zero {A Λ : Finset (ZMod N)}
    (h : IsCyclicSpectrum A Λ) {l l' : ZMod N} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hne : l ≠ l') :
    ∑ a ∈ A, ZMod.stdAddChar ((l - l') * a) = 0 :=
  h.2.2 l hl l' hl' hne

/-- Pontryagin self-duality bridge: $(A, \Lambda)$ is a cyclic spectral pair in `ZMod N` if and only
if the image of $\Lambda$ under `ZMod.stdAddCharEquiv N` is a character spectrum of $A$. -/
theorem isCyclicSpectrum_iff_isCharSpectrum {A Λ : Finset (ZMod N)} :
    IsCyclicSpectrum A Λ ↔
      AddCommGroup.IsCharSpectrum A (Λ.map (stdAddCharEquiv N).toEmbedding) := by
  rw [isCyclicSpectrum_iff, AddCommGroup.isCharSpectrum_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun χ _ g ↦ χ.norm_apply g, fun χ hχ χ' hχ' hne ↦ ?_⟩,
     fun ⟨_, h⟩ l hl l' hl' hne ↦ ?_⟩
  · rcases Finset.mem_map.mp hχ with ⟨l, hl, rfl⟩
    rcases Finset.mem_map.mp hχ' with ⟨l', hl', rfl⟩
    have hl_ne : l ≠ l' := fun heq ↦ hne (congrArg (stdAddCharEquiv N).toEmbedding heq)
    change ∑ a ∈ A, (stdAddCharEquiv N l - stdAddCharEquiv N l') a = 0
    simp_rw [← map_sub, stdAddCharEquiv_apply_mul]
    exact h l hl l' hl' hl_ne
  · have hχ_mem : stdAddCharEquiv N l ∈ Λ.map (stdAddCharEquiv N).toEmbedding :=
      Finset.mem_map_of_mem (stdAddCharEquiv N).toEmbedding hl
    have hχ'_mem : stdAddCharEquiv N l' ∈ Λ.map (stdAddCharEquiv N).toEmbedding :=
      Finset.mem_map_of_mem (stdAddCharEquiv N).toEmbedding hl'
    have hχ_ne : stdAddCharEquiv N l ≠ stdAddCharEquiv N l' :=
      (stdAddCharEquiv N).injective.ne hne
    have hsum := h _ hχ_mem _ hχ'_mem hχ_ne
    simp_rw [← map_sub, stdAddCharEquiv_apply_mul] at hsum
    exact hsum

/-- A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ (`[NeZero N]`) is a spectral set if and only if
there exists a subset $\Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$ forming a cyclic spectral pair
`IsCyclicSpectrum A Λ`. -/
theorem isSpectralSet_iff_exists_isCyclicSpectrum {A : Finset (ZMod N)} :
    AddCommGroup.IsSpectralSet A ↔ ∃ Λ : Finset (ZMod N), IsCyclicSpectrum A Λ := by
  rw [AddCommGroup.isSpectralSet_iff]
  refine ⟨fun ⟨Γ, hΓ⟩ ↦ ⟨Γ.map (stdAddCharEquiv N).symm.toEmbedding, ?_⟩,
    fun ⟨Λ, hΛ⟩ ↦ ⟨Λ.map (stdAddCharEquiv N).toEmbedding,
      isCyclicSpectrum_iff_isCharSpectrum.mp hΛ⟩⟩
  rw [isCyclicSpectrum_iff_isCharSpectrum]
  have hmap :
      (Γ.map (stdAddCharEquiv N).symm.toEmbedding).map (stdAddCharEquiv N).toEmbedding = Γ := by
    ext χ
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨?_, fun hχ ↦
      ⟨(stdAddCharEquiv N).symm χ, ⟨χ, hχ, rfl⟩, (stdAddCharEquiv N).apply_symm_apply χ⟩⟩
    rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    change (stdAddCharEquiv N) ((stdAddCharEquiv N).symm ξ) ∈ Γ
    rwa [(stdAddCharEquiv N).apply_symm_apply]
  rwa [hmap]

/-- Any pair of singletons $(\{a\}, \{l\})$ in `ZMod N` forms a cyclic spectral pair. -/
theorem isCyclicSpectrum_singleton (a l : ZMod N) :
    IsCyclicSpectrum ({a} : Finset (ZMod N)) ({l} : Finset (ZMod N)) := by
  rw [isCyclicSpectrum_iff_isCharSpectrum, Finset.map_singleton]
  exact AddCommGroup.isCharSpectrum_singleton a _ fun _ ↦ AddChar.norm_apply _ _

/-- The full group `(Finset.univ, Finset.univ)` forms a cyclic spectral pair in `ZMod N`. -/
theorem isCyclicSpectrum_univ :
    IsCyclicSpectrum (Finset.univ : Finset (ZMod N)) (Finset.univ : Finset (ZMod N)) := by
  rw [isCyclicSpectrum_iff_isCharSpectrum]
  have huniv :
      (Finset.univ : Finset (ZMod N)).map (stdAddCharEquiv N).toEmbedding = Finset.univ := by
    ext χ
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨(stdAddCharEquiv N).symm χ, (stdAddCharEquiv N).apply_symm_apply χ⟩
  rw [huniv]
  exact AddCommGroup.isCharSpectrum_univ

/-- Spatial translation invariance: translating $A$ by $t \in \mathbb{Z}/N\mathbb{Z}$ preserves
`IsCyclicSpectrum A Λ`. -/
theorem IsCyclicSpectrum.vadd_left {A Λ : Finset (ZMod N)} (h : IsCyclicSpectrum A Λ)
    (t : ZMod N) : IsCyclicSpectrum (t +ᵥ A) Λ :=
  isCyclicSpectrum_iff_isCharSpectrum.mpr
    ((isCyclicSpectrum_iff_isCharSpectrum.mp h).vadd_left t)

@[simp]
theorem isCyclicSpectrum_vadd_left_iff (t : ZMod N) (A Λ : Finset (ZMod N)) :
    IsCyclicSpectrum (t +ᵥ A) Λ ↔ IsCyclicSpectrum A Λ :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_left (-t), fun h ↦ h.vadd_left t⟩

/-- Frequency translation invariance: translating $\Lambda$ by $t \in \mathbb{Z}/N\mathbb{Z}$
preserves `IsCyclicSpectrum A Λ`. -/
theorem IsCyclicSpectrum.vadd_right {A Λ : Finset (ZMod N)} (h : IsCyclicSpectrum A Λ)
    (t : ZMod N) : IsCyclicSpectrum A (t +ᵥ Λ) := by
  have hinj : Function.Injective (fun x : ZMod N ↦ t +ᵥ x) := fun _ _ heq ↦ add_left_cancel heq
  refine ⟨h.nonempty_left, ?_, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  · rw [Finset.vadd_finset_def, Finset.card_image_of_injective Λ hinj, h.card_eq]
  · rcases Finset.mem_vadd_finset.mp hl₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_vadd_finset.mp hl₂ with ⟨m₂, hm₂, rfl⟩
    change ∑ a ∈ A, ZMod.stdAddChar (((t + m₁) - (t + m₂)) * a) = 0
    rw [add_sub_add_left_eq_sub]
    exact h.sum_stdAddChar_sub_mul_eq_zero hm₁ hm₂ fun heq ↦ hne (congrArg (t + ·) heq)

@[simp]
theorem isCyclicSpectrum_vadd_right_iff (t : ZMod N) (A Λ : Finset (ZMod N)) :
    IsCyclicSpectrum A (t +ᵥ Λ) ↔ IsCyclicSpectrum A Λ :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_right (-t), fun h ↦ h.vadd_right t⟩

/-- The $|\Lambda| \times |A|$ complex **Fourier submatrix**
$M_{A, \Lambda} = (\zeta_N^{\lambda a})_{\lambda \in \Lambda, a \in A}$ associated to subsets
$A, \Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$ (`[NeZero N]`). -/
@[expose] noncomputable def fourierSubmatrix (A Λ : Finset (ZMod N)) : Matrix Λ A ℂ :=
  Matrix.of fun l a ↦ ZMod.stdAddChar (l.1 * a.1)

theorem fourierSubmatrix_def (A Λ : Finset (ZMod N)) :
    fourierSubmatrix A Λ = Matrix.of fun l a ↦ ZMod.stdAddChar (l.1 * a.1) :=
  rfl

@[simp, grind =]
theorem fourierSubmatrix_apply (A Λ : Finset (ZMod N)) (l : Λ) (a : A) :
    fourierSubmatrix A Λ l a = ZMod.stdAddChar (l.1 * a.1) :=
  rfl

/-- Entries of the conjugate transpose $M_{A, \Lambda}^*$ satisfy
$(M_{A, \Lambda}^*)_{a, \lambda} = \zeta_N^{-\lambda a}$. -/
@[grind =]
theorem conjTranspose_fourierSubmatrix_apply (A Λ : Finset (ZMod N)) (a : A) (l : Λ) :
    (fourierSubmatrix A Λ).conjTranspose a l = ZMod.stdAddChar (-(l.1 * a.1)) := by
  rw [Matrix.conjTranspose_apply, fourierSubmatrix_apply, star_stdAddChar]

/-- The $(\lambda, \lambda')$-entry of $M_{A, \Lambda} M_{A, \Lambda}^*$ equals
$\sum_{a \in A} \zeta_N^{(\lambda - \lambda') a}$. -/
theorem mul_conjTranspose_fourierSubmatrix_apply (A Λ : Finset (ZMod N)) (l l' : Λ) :
    (fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose) l l' =
      ∑ a ∈ A, ZMod.stdAddChar ((l.1 - l'.1) * a) := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fourierSubmatrix_apply, conjTranspose_fourierSubmatrix_apply, ← AddChar.map_add_eq_mul]
  exact congrArg ZMod.stdAddChar (by ring)

/-- The $(a, a')$-entry of $M_{A, \Lambda}^* M_{A, \Lambda}$ equals
$\sum_{\lambda \in \Lambda} \zeta_N^{(a' - a) \lambda}$. -/
theorem conjTranspose_mul_fourierSubmatrix_apply (A Λ : Finset (ZMod N)) (a a' : A) :
    ((fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ) a a' =
      ∑ l ∈ Λ, ZMod.stdAddChar ((a'.1 - a.1) * l) := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort Λ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_fourierSubmatrix_apply, fourierSubmatrix_apply, ← AddChar.map_add_eq_mul]
  exact congrArg ZMod.stdAddChar (by ring)

/-- Four-way unitary matrix characterization of cyclic spectral pairs: for nonempty subsets
$A, \Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$ with $|A| = |\Lambda|$, the following are equivalent:
1. `IsCyclicSpectrum A Λ`;
2. $M_{A, \Lambda} M_{A, \Lambda}^* = |A| I_\Lambda$;
3. $M_{A, \Lambda}^* M_{A, \Lambda} = |A| I_A$;
4. `IsCyclicSpectrum Λ A`. -/
theorem isCyclicSpectrum_tfae {A Λ : Finset (ZMod N)} (hne : A.Nonempty)
    (hcard : A.card = Λ.card) :
    List.TFAE
      [IsCyclicSpectrum A Λ,
       fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose =
         (A.card : ℂ) • (1 : Matrix Λ Λ ℂ),
       (fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ =
         (A.card : ℂ) • (1 : Matrix A A ℂ),
       IsCyclicSpectrum Λ A] := by
  have hΛ_ne : Λ.Nonempty := Finset.card_pos.mp (hcard ▸ hne.card_pos)
  have hk_ne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have h12 : IsCyclicSpectrum A Λ ↔
      fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose =
        (A.card : ℂ) • (1 : Matrix Λ Λ ℂ) := by
    rw [isCyclicSpectrum_iff]
    refine ⟨fun ⟨_, _, horth⟩ ↦ ?_, fun hmat ↦ ⟨hne, hcard, fun l hl l' hl' hne_l ↦ ?_⟩⟩
    · ext l l'
      rw [mul_conjTranspose_fourierSubmatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases heq : l = l'
      · subst heq
        simp
      · have hne_val : l.1 ≠ l'.1 := Subtype.coe_ne_coe.mpr heq
        rw [ite_eq_right heq, mul_zero, horth l.1 l.2 l'.1 l'.2 hne_val]
    · have hentry := congrFun (congrFun hmat ⟨l, hl⟩) ⟨l', hl'⟩
      have hsub_ne : (⟨l, hl⟩ : Λ) ≠ ⟨l', hl'⟩ := fun heq ↦ hne_l (congrArg Subtype.val heq)
      rwa [mul_conjTranspose_fourierSubmatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        ite_eq_right hsub_ne, smul_zero] at hentry
  have h34 : (fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ =
        (A.card : ℂ) • (1 : Matrix A A ℂ) ↔
      IsCyclicSpectrum Λ A := by
    rw [isCyclicSpectrum_iff]
    refine ⟨fun hmat ↦ ⟨hΛ_ne, hcard.symm, fun a ha a' ha' hne_a ↦ ?_⟩, fun ⟨_, _, horth⟩ ↦ ?_⟩
    · have hentry := congrFun (congrFun hmat ⟨a', ha'⟩) ⟨a, ha⟩
      have hsub_ne : (⟨a', ha'⟩ : A) ≠ ⟨a, ha⟩ :=
        fun heq ↦ hne_a (congrArg Subtype.val heq).symm
      rwa [conjTranspose_mul_fourierSubmatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        ite_eq_right hsub_ne, smul_zero] at hentry
    · ext a a'
      rw [conjTranspose_mul_fourierSubmatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases heq : a = a'
      · subst heq
        simp [hcard]
      · have hne_val : a'.1 ≠ a.1 := fun hval ↦ heq (Subtype.ext hval.symm)
        rw [ite_eq_right heq, mul_zero, horth a'.1 a'.2 a.1 a.2 hne_val]
  have h23 : fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose =
        (A.card : ℂ) • (1 : Matrix Λ Λ ℂ) ↔
      (fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ =
        (A.card : ℂ) • (1 : Matrix A A ℂ) := by
    let f : A ≃ Λ := Fintype.equivOfCardEq (by simp [hcard])
    let P : Matrix A A ℂ := ((A.card : ℂ)⁻¹ • fourierSubmatrix A Λ).submatrix f id
    let Q : Matrix A A ℂ := (fourierSubmatrix A Λ).conjTranspose.submatrix id f
    have hPQ_entry : ∀ a₁ a₂ : A,
        (P * Q) a₁ a₂ =
          (A.card : ℂ)⁻¹ *
            (fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose) (f a₁) (f a₂) := by
      intro a₁ a₂
      simp only [P, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hQP_entry : ∀ a₁ a₂ : A,
        (Q * P) a₁ a₂ =
          (A.card : ℂ)⁻¹ *
            ((fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ) a₁ a₂ := by
      intro a₁ a₂
      simp only [P, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
        smul_eq_mul]
      calc (∑ b : A, (fourierSubmatrix A Λ).conjTranspose a₁ (f b) *
              ((A.card : ℂ)⁻¹ * fourierSubmatrix A Λ (f b) a₂))
          = (A.card : ℂ)⁻¹ * ∑ b : A,
              (fourierSubmatrix A Λ).conjTranspose a₁ (f b) * fourierSubmatrix A Λ (f b) a₂ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (A.card : ℂ)⁻¹ * ∑ l : Λ,
              (fourierSubmatrix A Λ).conjTranspose a₁ l * fourierSubmatrix A Λ l a₂ := by
            rw [f.sum_comp (fun l : Λ ↦
              (fourierSubmatrix A Λ).conjTranspose a₁ l * fourierSubmatrix A Λ l a₂)]
    have hPQ_iff : P * Q = 1 ↔
        fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose =
          (A.card : ℂ) • (1 : Matrix Λ Λ ℂ) := by
      refine ⟨fun hPQ ↦ ?_, fun hMM ↦ ?_⟩
      · ext l₁ l₂
        have he := congrFun (congrFun hPQ (f.symm l₁)) (f.symm l₂)
        rw [hPQ_entry, f.apply_symm_apply, f.apply_symm_apply] at he
        rw [← one_mul ((fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose) l₁ l₂),
          ← mul_inv_cancel₀ hk_ne, mul_assoc, he]
        simp only [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, f.symm.injective.eq_iff]
      · ext a₁ a₂
        rw [hPQ_entry, hMM]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, f.injective.eq_iff,
          inv_mul_cancel_left₀ hk_ne]
    have hQP_iff : Q * P = 1 ↔
        (fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ =
          (A.card : ℂ) • (1 : Matrix A A ℂ) := by
      refine ⟨fun hQP ↦ ?_, fun hMM ↦ ?_⟩
      · ext a₁ a₂
        have he := congrFun (congrFun hQP a₁) a₂
        rw [hQP_entry] at he
        rw [← one_mul (((fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ) a₁ a₂),
          ← mul_inv_cancel₀ hk_ne, mul_assoc, he, Matrix.smul_apply, smul_eq_mul]
      · ext a₁ a₂
        rw [hQP_entry, hMM, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hk_ne]
    exact hPQ_iff.symm.trans (mul_eq_one_comm.trans hQP_iff)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- If `IsCyclicSpectrum A Λ`, the rows of `fourierSubmatrix A Λ` are pairwise orthogonal of
squared norm $|A|$: $M_{A, \Lambda} M_{A, \Lambda}^* = |A| I_\Lambda$. -/
theorem IsCyclicSpectrum.mul_conjTranspose_fourierSubmatrix {A Λ : Finset (ZMod N)}
    (h : IsCyclicSpectrum A Λ) :
    fourierSubmatrix A Λ * (fourierSubmatrix A Λ).conjTranspose =
      (A.card : ℂ) • (1 : Matrix Λ Λ ℂ) :=
  ((isCyclicSpectrum_tfae h.nonempty_left h.card_eq).out 1 2).mp h

/-- If `IsCyclicSpectrum A Λ`, the columns of `fourierSubmatrix A Λ` are pairwise orthogonal of
squared norm $|A|$: $M_{A, \Lambda}^* M_{A, \Lambda} = |A| I_A$. -/
theorem IsCyclicSpectrum.conjTranspose_mul_fourierSubmatrix {A Λ : Finset (ZMod N)}
    (h : IsCyclicSpectrum A Λ) :
    (fourierSubmatrix A Λ).conjTranspose * fourierSubmatrix A Λ =
      (A.card : ℂ) • (1 : Matrix A A ℂ) :=
  ((isCyclicSpectrum_tfae h.nonempty_left h.card_eq).out 1 3).mp h

/-- Symmetry of cyclic spectral pairs: if $\Lambda$ is a cyclic spectrum of $A$ in `ZMod N`, then
$A$ is a cyclic spectrum of $\Lambda$ in `ZMod N`. -/
theorem IsCyclicSpectrum.symm {A Λ : Finset (ZMod N)} (h : IsCyclicSpectrum A Λ) :
    IsCyclicSpectrum Λ A :=
  ((isCyclicSpectrum_tfae h.nonempty_left h.card_eq).out 1 4).mp h

/-- Symmetry equivalence `IsCyclicSpectrum A Λ ↔ IsCyclicSpectrum Λ A` on `ZMod N`. -/
@[grind =]
theorem isCyclicSpectrum_comm {A Λ : Finset (ZMod N)} :
    IsCyclicSpectrum A Λ ↔ IsCyclicSpectrum Λ A :=
  ⟨IsCyclicSpectrum.symm, IsCyclicSpectrum.symm⟩

end CyclicSpectrum

/-! ### Additive Order and Cyclotomic Characterization of Cyclic Spectra -/

section CyclotomicSpectrum

variable {N : ℕ} [NeZero N]

/-- For every $d \in \mathbb{Z}/N\mathbb{Z}$ (`[NeZero N]`), the complex root of unity
$\zeta_N^d = \mathrm{stdAddChar}(d)$ is a primitive $\mathrm{addOrderOf}(d)$-th root of unity in
$\mathbb{C}$. -/
theorem isPrimitiveRoot_stdAddChar (d : ZMod N) :
    IsPrimitiveRoot (ZMod.stdAddChar d) (addOrderOf d) := by
  have hpow_eq_one : ∀ m : ℕ, (ZMod.stdAddChar d) ^ m = 1 ↔ addOrderOf d ∣ m := fun m ↦ by
    rw [← AddChar.map_nsmul_eq_pow, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, addOrderOf_dvd_iff_nsmul_eq_zero]
  exact IsPrimitiveRoot.iff_def (ZMod.stdAddChar d) (addOrderOf d) |>.mpr
    ⟨(hpow_eq_one (addOrderOf d)).mpr dvd_rfl, fun m hm ↦ (hpow_eq_one m).mp hm⟩

/-- Explicit order formula for `ZMod.stdAddChar d`: $\zeta_N^d$ is a primitive
$(N / \gcd(N, \mathrm{val}(d)))$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_stdAddChar_div_gcd (d : ZMod N) :
    IsPrimitiveRoot (ZMod.stdAddChar d) (N / Nat.gcd N d.val) := by
  have hord : addOrderOf d = N / Nat.gcd N d.val := by
    rw [ZMod.addOrderOf_eq_div_gcd, Nat.gcd_comm]
  exact hord ▸ isPrimitiveRoot_stdAddChar d

/-- Evaluating `ZMod.maskPoly w` at $\zeta_N^d = \mathrm{stdAddChar}(d)$ computes the twisted
character sum $\sum_{a \in \mathbb{Z}/N\mathbb{Z}} w(a) \zeta_N^{d a}$. -/
theorem sum_mul_stdAddChar_eq_aeval_maskPoly (w : ZMod N → ℤ) (d : ZMod N) :
    (∑ a : ZMod N, (w a : ℂ) * ZMod.stdAddChar (d * a)) =
      Polynomial.aeval (ZMod.stdAddChar d) (ZMod.maskPoly w) := by
  rw [ZMod.maskPoly_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.aeval_monomial, eq_intCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_comm a d]

/-- Cyclotomic vanishing criterion for integer-weighted multisets on `ZMod N`:
$\sum_{a \in \mathbb{Z}/N\mathbb{Z}} w(a) \zeta_N^{d a} = 0$ if and only if
$\Phi_{\mathrm{addOrderOf}(d)}(X)$ divides `ZMod.maskPoly w` in $\mathbb{Z}[X]$. -/
theorem sum_mul_stdAddChar_eq_zero_iff_cyclotomic_dvd (w : ZMod N → ℤ) (d : ZMod N) :
    (∑ a : ZMod N, (w a : ℂ) * ZMod.stdAddChar (d * a)) = 0 ↔
      Polynomial.cyclotomic (addOrderOf d) ℤ ∣ ZMod.maskPoly w := by
  rw [sum_mul_stdAddChar_eq_aeval_maskPoly]
  exact (isPrimitiveRoot_stdAddChar d).aeval_eq_zero_iff_cyclotomic_int_dvd
    (isOfFinAddOrder_of_finite d).addOrderOf_pos.ne' (ZMod.maskPoly w)

/-- Evaluating the mask polynomial `ZMod.setMaskPoly A` at $\zeta_N^d = \mathrm{stdAddChar}(d)$
equals the exponential sum $\sum_{a \in A} \zeta_N^{d a}$. -/
theorem sum_stdAddChar_eq_aeval_setMaskPoly (A : Finset (ZMod N)) (d : ZMod N) :
    (∑ a ∈ A, ZMod.stdAddChar (d * a)) =
      Polynomial.aeval (ZMod.stdAddChar d) (ZMod.setMaskPoly A) := by
  rw [ZMod.setMaskPoly_eq_maskPoly, ← sum_mul_stdAddChar_eq_aeval_maskPoly]
  simp_rw [ZMod.setWeight_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Three-way cyclotomic equivalence for subset exponential sums on `ZMod N`: for any subset
$A \subseteq \mathbb{Z}/N\mathbb{Z}$ and $d \in \mathbb{Z}/N\mathbb{Z}$, the following are
equivalent:
1. $\sum_{a \in A} \zeta_N^{d a} = 0$;
2. $A(\zeta_N^d) = 0$;
3. $\Phi_{\mathrm{addOrderOf}(d)}(X) \mid A(X)$ in $\mathbb{Z}[X]$. -/
theorem sum_stdAddChar_eq_zero_tfae (A : Finset (ZMod N)) (d : ZMod N) :
    List.TFAE
      [∑ a ∈ A, ZMod.stdAddChar (d * a) = 0,
       Polynomial.aeval (ZMod.stdAddChar d) (ZMod.setMaskPoly A) = 0,
       Polynomial.cyclotomic (addOrderOf d) ℤ ∣ ZMod.setMaskPoly A] := by
  tfae_have 1 ↔ 2 := by rw [sum_stdAddChar_eq_aeval_setMaskPoly]
  tfae_have 2 ↔ 3 :=
    (isPrimitiveRoot_stdAddChar d).aeval_eq_zero_iff_cyclotomic_int_dvd
      (isOfFinAddOrder_of_finite d).addOrderOf_pos.ne' (ZMod.setMaskPoly A)
  tfae_finish

/-- Cyclotomic vanishing criterion for finite subsets $A \subseteq \mathbb{Z}/N\mathbb{Z}$:
$\sum_{a \in A} \zeta_N^{d a} = 0$ if and only if $\Phi_{\mathrm{addOrderOf}(d)}(X)$ divides
`ZMod.setMaskPoly A` in $\mathbb{Z}[X]$. -/
theorem sum_stdAddChar_eq_zero_iff_cyclotomic_dvd (A : Finset (ZMod N)) (d : ZMod N) :
    (∑ a ∈ A, ZMod.stdAddChar (d * a)) = 0 ↔
      Polynomial.cyclotomic (addOrderOf d) ℤ ∣ ZMod.setMaskPoly A :=
  (sum_stdAddChar_eq_zero_tfae A d).out 1 3

/-- Cyclotomic characterization of cyclic spectral pairs via `ZMod.setMaskPoly A`:
`IsCyclicSpectrum A Λ` holds if and only if $A$ is nonempty, $|A| = |\Lambda|$, and
$\Phi_{\mathrm{addOrderOf}(\lambda - \lambda')}(X) \mid A(X)$ in $\mathbb{Z}[X]$ for all distinct
$\lambda, \lambda' \in \Lambda$. -/
theorem isCyclicSpectrum_iff_cyclotomic_dvd {A Λ : Finset (ZMod N)} :
    IsCyclicSpectrum A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' →
          Polynomial.cyclotomic (addOrderOf (l - l')) ℤ ∣ ZMod.setMaskPoly A := by
  simp_rw [isCyclicSpectrum_iff, sum_stdAddChar_eq_zero_iff_cyclotomic_dvd]

/-- Dual cyclotomic characterization of cyclic spectral pairs via `ZMod.setMaskPoly Λ`:
`IsCyclicSpectrum A Λ` holds if and only if $\Lambda$ is nonempty, $|A| = |\Lambda|$, and
$\Phi_{\mathrm{addOrderOf}(a - a')}(X) \mid \Lambda(X)$ in $\mathbb{Z}[X]$ for all distinct
$a, a' \in A$. -/
theorem isCyclicSpectrum_iff_cyclotomic_dvd_right {A Λ : Finset (ZMod N)} :
    IsCyclicSpectrum A Λ ↔
      Λ.Nonempty ∧ A.card = Λ.card ∧
        ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
          Polynomial.cyclotomic (addOrderOf (a - a')) ℤ ∣ ZMod.setMaskPoly Λ := by
  rw [isCyclicSpectrum_comm, isCyclicSpectrum_iff_cyclotomic_dvd, eq_comm (a := Λ.card)]

/-- For a nonempty subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$, `IsCyclicSpectrum A Λ` holds if and
only if $|A| = |\Lambda|$ and $\Phi_{\mathrm{addOrderOf}(\lambda - \lambda')}(X) \mid A(X)$ in
$\mathbb{Z}[X]$ for all distinct $\lambda, \lambda' \in \Lambda$. -/
theorem isCyclicSpectrum_iff_card_and_cyclotomic_dvd {A Λ : Finset (ZMod N)} (hA : A.Nonempty) :
    IsCyclicSpectrum A Λ ↔
      A.card = Λ.card ∧
        ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' →
          Polynomial.cyclotomic (addOrderOf (l - l')) ℤ ∣ ZMod.setMaskPoly A := by
  rw [isCyclicSpectrum_iff_cyclotomic_dvd, and_iff_right hA]

/-- For a nonempty frequency set $\Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$, `IsCyclicSpectrum A Λ`
holds if and only if $|A| = |\Lambda|$ and $\Phi_{\mathrm{addOrderOf}(a - a')}(X) \mid \Lambda(X)$
in $\mathbb{Z}[X]$ for all distinct $a, a' \in A$. -/
theorem isCyclicSpectrum_iff_card_and_cyclotomic_dvd_right {A Λ : Finset (ZMod N)}
    (hΛ : Λ.Nonempty) :
    IsCyclicSpectrum A Λ ↔
      A.card = Λ.card ∧
        ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
          Polynomial.cyclotomic (addOrderOf (a - a')) ℤ ∣ ZMod.setMaskPoly Λ := by
  rw [isCyclicSpectrum_iff_cyclotomic_dvd_right, and_iff_right hΛ]

/-- Projection from `IsCyclicSpectrum A Λ` to cyclotomic divisibility of `ZMod.setMaskPoly A` at
distinct frequency differences $\lambda - \lambda'$. -/
theorem IsCyclicSpectrum.cyclotomic_addOrderOf_sub_dvd_left {A Λ : Finset (ZMod N)}
    (h : IsCyclicSpectrum A Λ) {l l' : ZMod N} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hne : l ≠ l') :
    Polynomial.cyclotomic (addOrderOf (l - l')) ℤ ∣ ZMod.setMaskPoly A :=
  (isCyclicSpectrum_iff_cyclotomic_dvd.mp h).2.2 l hl l' hl' hne

/-- Dual projection from `IsCyclicSpectrum A Λ` to cyclotomic divisibility of `ZMod.setMaskPoly Λ`
at distinct spatial differences $a - a'$. -/
theorem IsCyclicSpectrum.cyclotomic_addOrderOf_sub_dvd_right {A Λ : Finset (ZMod N)}
    (h : IsCyclicSpectrum A Λ) {a a' : ZMod N} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    Polynomial.cyclotomic (addOrderOf (a - a')) ℤ ∣ ZMod.setMaskPoly Λ :=
  h.symm.cyclotomic_addOrderOf_sub_dvd_left ha ha' hne

end CyclotomicSpectrum

/-! ### Prime-Power Cardinality Divisibility and Prime Coset Equidistribution -/

section PrimeDivisibility

variable {N : ℕ} [NeZero N]

/-- If $\Phi_{p^\alpha}(X)$ ($p$ prime, $\alpha \ge 1$) divides `ZMod.maskPoly w` in
$\mathbb{Z}[X]$, then $p$ divides the total weight $\sum_{x \in \mathbb{Z}/N\mathbb{Z}} w(x)$. -/
theorem prime_dvd_sum_of_cyclotomic_prime_pow_dvd_maskPoly {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    {w : ZMod N → ℤ} (hdvd : Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.maskPoly w) :
    (p : ℤ) ∣ ∑ x : ZMod N, w x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : α ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ⟩ := hdvd
  have heval := congrArg (Polynomial.eval 1) hQ
  rw [ZMod.eval_one_maskPoly, Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_prime_pow]
    at heval
  exact ⟨Q.eval 1, heval⟩

/-- If $\Phi_{p^\alpha}(X)$ ($p$ prime, $\alpha \ge 1$) divides `ZMod.setMaskPoly A` in
$\mathbb{Z}[X]$, then $p \mid |A|$. -/
theorem prime_dvd_card_of_cyclotomic_prime_pow_dvd {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    {A : Finset (ZMod N)} (hdvd : Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.setMaskPoly A) :
    p ∣ A.card := by
  rw [ZMod.setMaskPoly_eq_maskPoly] at hdvd
  have hsum_dvd := prime_dvd_sum_of_cyclotomic_prime_pow_dvd_maskPoly hp hα hdvd
  have hsum_card : (∑ x : ZMod N, ZMod.setWeight A x) = (A.card : ℤ) := by
    rw [← ZMod.eval_one_maskPoly, ← ZMod.setMaskPoly_eq_maskPoly, ZMod.eval_one_setMaskPoly]
  rw [hsum_card] at hsum_dvd
  exact Int.ofNat_dvd.mp hsum_dvd

/-- If $\Phi_p(X)$ ($p$ prime) divides `ZMod.setMaskPoly A` in $\mathbb{Z}[X]$, then
$p \mid |A|$. -/
theorem prime_dvd_card_of_cyclotomic_prime_dvd {p : ℕ} (hp : p.Prime) {A : Finset (ZMod N)}
    (hdvd : Polynomial.cyclotomic p ℤ ∣ ZMod.setMaskPoly A) :
    p ∣ A.card :=
  prime_dvd_card_of_cyclotomic_prime_pow_dvd hp le_rfl (by simpa only [pow_one] using hdvd)

private lemma sum_range_card_inter_grid {d : ℕ} (hd : d ∣ N) (A : Finset (ZMod N)) :
    ∑ r ∈ Finset.range d, (A ∩ ZMod.grid (r : ZMod N) d).card = A.card := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos N)
  have hd_le : d ≤ N := Nat.le_of_dvd (NeZero.pos N) hd
  have hmod_cast : ∀ r < d, ((r : ZMod N).val) % d = r := fun r hr ↦ by
    rw [ZMod.val_natCast_of_lt (hr.trans_le hd_le), Nat.mod_eq_of_lt hr]
  rw [← Finset.card_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    refine ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨a.val % d, Nat.mod_lt a.val hd_pos, ha, ?_⟩⟩
    rw [ZMod.mem_grid_iff_mod_eq hd, hmod_cast (a.val % d) (Nat.mod_lt a.val hd_pos)]
  · intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    have hm₁ := (ZMod.mem_grid_iff_mod_eq hd).mp (Finset.mem_inter.mp ha₁).2
    have hm₂ := (ZMod.mem_grid_iff_mod_eq hd).mp (Finset.mem_inter.mp ha₂).2
    rw [hmod_cast r₁ hr₁] at hm₁
    rw [hmod_cast r₂ hr₂] at hm₂
    exact hne (hm₁.symm.trans hm₂)

/-- For a prime $p \mid N$, $\Phi_p(X) \mid A(X)$ in $\mathbb{Z}[X]$ if and only if
$p |A \cap (x + p\mathbb{Z}/N\mathbb{Z})| = |A|$ for every $x \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem cyclotomic_prime_dvd_setMaskPoly_iff_mul_card_inter_grid {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) {A : Finset (ZMod N)} :
    Polynomial.cyclotomic p ℤ ∣ ZMod.setMaskPoly A ↔
      ∀ x : ZMod N, p * (A ∩ ZMod.grid x p).card = A.card := by
  have hiff := ZMod.cyclotomic_prime_pow_dvd_setMaskPoly_iff hp le_rfl
    (by simpa only [pow_one] using hpN) A
  simp_rw [Nat.sub_self, ZMod.plane_zero, Finset.inter_univ, ZMod.plane_def, pow_one] at hiff
  exact hiff

/-- If $p$ is a prime dividing $N$ and $\Phi_p(X) \mid A(X)$ in $\mathbb{Z}[X]$, then every coset
`ZMod.grid x p` of $p\mathbb{Z}/N\mathbb{Z}$ intersects $A$ in $|A| / p$ elements. -/
theorem card_inter_grid_eq_div_of_cyclotomic_prime_dvd {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    {A : Finset (ZMod N)} (hdvd : Polynomial.cyclotomic p ℤ ∣ ZMod.setMaskPoly A) (x : ZMod N) :
    (A ∩ ZMod.grid x p).card = A.card / p := by
  have hmul := (cyclotomic_prime_dvd_setMaskPoly_iff_mul_card_inter_grid hp hpN).mp hdvd x
  rw [← hmul, Nat.mul_div_right _ hp.pos]

/-- Prime coset equidistribution criterion: for a prime $p \mid N$, $\Phi_p(X)$ divides
`ZMod.setMaskPoly A` in $\mathbb{Z}[X]$ if and only if all cosets `ZMod.grid x p` of
$p\mathbb{Z}/N\mathbb{Z}$ contain the same number of elements of $A$. -/
theorem cyclotomic_prime_dvd_setMaskPoly_iff_card_inter_grid {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    {A : Finset (ZMod N)} :
    Polynomial.cyclotomic p ℤ ∣ ZMod.setMaskPoly A ↔
      ∀ x y : ZMod N, (A ∩ ZMod.grid x p).card = (A ∩ ZMod.grid y p).card := by
  refine ⟨fun hdvd x y ↦ ?_, fun heq ↦ ?_⟩
  · rw [card_inter_grid_eq_div_of_cyclotomic_prime_dvd hp hpN hdvd x,
      card_inter_grid_eq_div_of_cyclotomic_prime_dvd hp hpN hdvd y]
  · rw [cyclotomic_prime_dvd_setMaskPoly_iff_mul_card_inter_grid hp hpN]
    intro x
    rw [← sum_range_card_inter_grid hpN A]
    have hconst : (∑ r ∈ Finset.range p, (A ∩ ZMod.grid (r : ZMod N) p).card) =
        ∑ _r ∈ Finset.range p, (A ∩ ZMod.grid x p).card :=
      Finset.sum_congr rfl fun r _ ↦ heq (r : ZMod N) x
    rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]

end PrimeDivisibility

end ZMod

end PaperLib
