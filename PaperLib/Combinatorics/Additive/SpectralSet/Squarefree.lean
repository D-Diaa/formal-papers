module

public import PaperLib.Combinatorics.Additive.SpectralSet.Cyclic
public import PaperLib.Combinatorics.IntegerTiling.SubgroupReduction

import PaperLib.GroupTheory.FiniteAbelian.CyclicSubgroupProduct

/-!
# Square-Free Cyclic Tile-to-Spectral Theorem, Prime-Order Fuglede Theorem, and Benchmarks

This module establishes Tijdeman's coprime dilation bridge for
`PaperLib.AddCommGroup.IsTranslationalTile`, the unconditional square-free cyclic
subgroup-complement and tile-to-spectral theorem (Łaba–Meyerowitz; Shi, 2019), Łaba's
unconditional prime-order Fuglede theorem (2002), and concrete benchmark and sharpness examples on
$\mathbb{Z}/6\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$:

1. **Coprime dilation of cyclic tiles**:
   `PaperLib.AddCommGroup.IsTranslationalTile.card_dilateSet`,
   `PaperLib.AddCommGroup.IsTranslationalTile.dilateSet`,
   `PaperLib.AddCommGroup.IsTranslationalTile.card_dilateSetNat`, and
   `PaperLib.AddCommGroup.IsTranslationalTile.dilateSetNat` connect
   `PaperLib.AddCommGroup.IsTranslationalTile` on `ZMod M` (`[NeZero M]`) to `ZMod.dilateSet` and
   `ZMod.dilateSetNat`.
2. **Subgroup grids, annihilator duality, and square-free tile-to-spectral**:
   `PaperLib.ZMod.coe_grid_zero` and `PaperLib.ZMod.annihilatorFinset_zmultiples_natCast` identify
   $D$-grids `ZMod.grid 0 D` with `AddSubgroup.zmultiples (D : ZMod M)` and its annihilator with
   `ZMod.grid 0 (M / D)` under `ZMod.stdAddCharEquiv`. For square-free $M$,
   `PaperLib.ZMod.IsTiling.grid_card_of_squarefree`,
   `PaperLib.ZMod.isTiling_grid_card_of_squarefree`,
   `PaperLib.ZMod.isComplement_zmultiples_card_of_squarefree`, and
   `PaperLib.ZMod.isCyclicSpectrum_grid_div_card_of_squarefree` prove that every translational tile
   $A \subseteq \mathbb{Z}/M\mathbb{Z}$ admits the canonical subgroup tiling complement
   $|A|\mathbb{Z}/M\mathbb{Z}$ and cyclic spectrum $(M / |A|)\mathbb{Z}/M\mathbb{Z}$, yielding
   `PaperLib.ZMod.tileToSpectral_of_squarefree`.
3. **Prime-order Fuglede theorem (Łaba, 2002)**: for prime $p$,
   `PaperLib.ZMod.tileToSpectral_of_prime`, `PaperLib.ZMod.spectralToTile_of_prime`, and
   `PaperLib.ZMod.fugledeConjectureOn_of_prime` prove Fuglede's conjecture unconditionally on
   `ZMod p`, with explicit characterizations
   `PaperLib.ZMod.isTranslationalTile_iff_card_eq_one_or_card_eq_of_prime`,
   `PaperLib.ZMod.isSpectralSet_iff_card_eq_one_or_card_eq_of_prime`,
   `PaperLib.ZMod.isTranslationalTile_iff_card_eq_one_or_eq_univ_of_prime`,
   `PaperLib.ZMod.isSpectralSet_iff_card_eq_one_or_eq_univ_of_prime`, and
   `PaperLib.ZMod.isSpectralSet_tfae_of_prime`.
4. **Benchmarks on `ZMod 6` and sharpness on `ZMod 4`**:
   `PaperLib.ZMod.isTiling_grid_of_cyclotomic_prime_dvd_of_card_eq`,
   `PaperLib.ZMod.tileToSpectral_zmod_six`, `PaperLib.ZMod.spectralToTile_zmod_six`, and
   `PaperLib.ZMod.fugledeConjectureOn_zmod_six` verify Fuglede's conjecture on
   $\mathbb{Z}/6\mathbb{Z}$, accompanied by concrete spectral/non-spectral benchmarks and the
   $\mathbb{Z}/4\mathbb{Z}$ square-free sharpness counterexample
   `PaperLib.ZMod.zmod_four_squarefree_sharpness`.

## Main declarations

* `PaperLib.AddCommGroup.IsTranslationalTile.card_dilateSetNat`,
  `PaperLib.AddCommGroup.IsTranslationalTile.dilateSetNat`,
  `PaperLib.AddCommGroup.IsTranslationalTile.card_dilateSet`,
  `PaperLib.AddCommGroup.IsTranslationalTile.dilateSet`.
* `PaperLib.ZMod.coe_grid_zero`, `PaperLib.ZMod.annihilatorFinset_zmultiples_natCast`,
  `PaperLib.ZMod.isCyclicSpectrum_grid_div_of_isTiling_grid`,
  `PaperLib.ZMod.isTiling_grid_of_cyclotomic_prime_dvd_of_card_eq`.
* `PaperLib.ZMod.IsTiling.grid_card_of_squarefree`,
  `PaperLib.ZMod.isTiling_grid_card_of_squarefree`,
  `PaperLib.ZMod.isComplement_zmultiples_card_of_squarefree`,
  `PaperLib.ZMod.isCyclicSpectrum_grid_div_card_of_squarefree`,
  `PaperLib.ZMod.tileToSpectral_of_squarefree`.
* `PaperLib.ZMod.tileToSpectral_of_prime`, `PaperLib.ZMod.spectralToTile_of_prime`,
  `PaperLib.ZMod.fugledeConjectureOn_of_prime`,
  `PaperLib.ZMod.isTranslationalTile_iff_card_eq_one_or_card_eq_of_prime`,
  `PaperLib.ZMod.isSpectralSet_iff_card_eq_one_or_card_eq_of_prime`,
  `PaperLib.ZMod.isTranslationalTile_iff_card_eq_one_or_eq_univ_of_prime`,
  `PaperLib.ZMod.isSpectralSet_iff_card_eq_one_or_eq_univ_of_prime`,
  `PaperLib.ZMod.isSpectralSet_tfae_of_prime`.
* `PaperLib.ZMod.tileToSpectral_zmod_six`, `PaperLib.ZMod.spectralToTile_zmod_six`,
  `PaperLib.ZMod.fugledeConjectureOn_zmod_six`,
  `PaperLib.ZMod.isTiling_pair_zero_one_grid_zmod_six`,
  `PaperLib.ZMod.isTiling_triple_grid_zmod_six`,
  `PaperLib.ZMod.isCyclicSpectrum_pair_zero_one_zmod_six`,
  `PaperLib.ZMod.isCyclicSpectrum_triple_zmod_six`, `PaperLib.ZMod.isTiling_zero_three_zmod_six`,
  `PaperLib.ZMod.isCyclicSpectrum_zero_three_self_zmod_six`,
  `PaperLib.ZMod.isCyclicSpectrum_zero_three_zero_one_zmod_six`,
  `PaperLib.ZMod.not_isSpectralSet_and_not_isTranslationalTile_four_zmod_six`,
  `PaperLib.ZMod.zmod_four_squarefree_sharpness`.
-/

public section

namespace PaperLib

open scoped BigOperators Pointwise

/-! ### Coprime Dilation of Translational Tiles on `ZMod M` -/

namespace AddCommGroup

section CoprimeDilation

variable {M : ℕ} [NeZero M]

/-- Tijdeman's coprime dilation lemma (natural-number cardinality) for translational tiles on
$\mathbb{Z}/M\mathbb{Z}$: if $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is a translational tile and
$\gcd(r, |A|) = 1$, then $|r \cdot A| = |A|$. -/
theorem IsTranslationalTile.card_dilateSetNat {A : Finset (ZMod M)} (h : IsTranslationalTile A)
    {r : ℕ} (hr : Nat.Coprime r A.card) : (_root_.ZMod.dilateSetNat r A).card = A.card := by
  obtain ⟨B, hB⟩ := ZMod.isTranslationalTile_iff_exists_isTiling.mp h
  exact hB.card_dilateSetNat hr

/-- Tijdeman's coprime dilation lemma (natural-number multiplier) for translational tiles on
$\mathbb{Z}/M\mathbb{Z}$: if $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is a translational tile and
$\gcd(r, |A|) = 1$, then $r \cdot A$ is a translational tile. -/
theorem IsTranslationalTile.dilateSetNat {A : Finset (ZMod M)} (h : IsTranslationalTile A)
    {r : ℕ} (hr : Nat.Coprime r A.card) :
    IsTranslationalTile (_root_.ZMod.dilateSetNat r A) := by
  obtain ⟨B, hB⟩ := ZMod.isTranslationalTile_iff_exists_isTiling.mp h
  exact ZMod.isTranslationalTile_iff_exists_isTiling.mpr ⟨B, hB.dilateSetNat_left hr⟩

/-- Tijdeman's coprime dilation lemma (integer cardinality) for translational tiles on
$\mathbb{Z}/M\mathbb{Z}$: if $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is a translational tile and
$r \in \mathbb{Z}$ is coprime to $|A|$, then $|r \cdot A| = |A|$. -/
theorem IsTranslationalTile.card_dilateSet {A : Finset (ZMod M)} (h : IsTranslationalTile A)
    {r : ℤ} (hr : IsCoprime r (A.card : ℤ)) : (_root_.ZMod.dilateSet r A).card = A.card := by
  obtain ⟨B, hB⟩ := ZMod.isTranslationalTile_iff_exists_isTiling.mp h
  exact hB.card_dilateSet hr

/-- Tijdeman's coprime dilation lemma (integer multiplier) for translational tiles on
$\mathbb{Z}/M\mathbb{Z}$: if $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is a translational tile and
$r \in \mathbb{Z}$ is coprime to $|A|$, then $r \cdot A$ is a translational tile. -/
theorem IsTranslationalTile.dilateSet {A : Finset (ZMod M)} (h : IsTranslationalTile A)
    {r : ℤ} (hr : IsCoprime r (A.card : ℤ)) : IsTranslationalTile (_root_.ZMod.dilateSet r A) := by
  obtain ⟨B, hB⟩ := ZMod.isTranslationalTile_iff_exists_isTiling.mp h
  exact ZMod.isTranslationalTile_iff_exists_isTiling.mpr ⟨B, hB.dilateSet_left hr⟩

end CoprimeDilation

end AddCommGroup

namespace ZMod

open _root_.ZMod

/-! ### Subgroup Grids, Annihilator Duality, and Prime Equidistribution Tilings -/

section SubgroupGridBridge

/-- On `ZMod M` (`[NeZero M]`), the zero-based $D$-grid `ZMod.grid 0 D` coincides as a subset of
`ZMod M` with the cyclic additive subgroup `AddSubgroup.zmultiples (D : ZMod M)`. -/
theorem coe_grid_zero {M : ℕ} [NeZero M] (D : ℕ) :
    ((grid (0 : ZMod M) D : Finset (ZMod M)) : Set (ZMod M)) =
      (AddSubgroup.zmultiples (D : ZMod M) : Set (ZMod M)) := by
  ext x
  simp only [mem_grid_iff, zero_add, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(y.val : ℤ), ?_⟩, fun ⟨k, hk⟩ ↦ ⟨(k : ZMod M), ?_⟩⟩
  · rw [zsmul_eq_mul, Int.cast_natCast, natCast_zmod_val, mul_comm, hy]
  · rw [← hk, zsmul_eq_mul, mul_comm]

/-- For any divisor $D \mid M$ (`[NeZero M]`), the character annihilator of the cyclic subgroup
$D\mathbb{Z}/M\mathbb{Z} = \mathrm{zmultiples}(D)$ equals the image of
$(M / D)\mathbb{Z}/M\mathbb{Z}$ (`ZMod.grid 0 (M / D)`) under Pontryagin self-duality
`ZMod.stdAddCharEquiv M`. -/
theorem annihilatorFinset_zmultiples_natCast {M : ℕ} [NeZero M] {D : ℕ} (hD : D ∣ M) :
    AddSubgroup.annihilatorFinset (AddSubgroup.zmultiples (D : ZMod M)) =
      (grid 0 (M / D)).map (stdAddCharEquiv M).toEmbedding := by
  have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hD (NeZero.pos M)
  ext χ
  obtain ⟨l, rfl⟩ := (stdAddCharEquiv M).surjective χ
  rw [AddSubgroup.mem_annihilatorFinset_iff, Finset.mem_map]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hl0 : l * (D : ZMod M) = 0 := by
      have h1 : stdAddChar (l * (D : ZMod M)) = 1 := by
        rw [← stdAddCharEquiv_apply_mul]
        exact h (D : ZMod M) (AddSubgroup.mem_zmultiples _)
      exact injective_stdAddChar (h1.trans (stdAddChar (N := M)).map_zero_eq_one.symm)
    have hcast0 : ((l.val * D : ℕ) : ZMod M) = 0 := by
      rw [Nat.cast_mul, natCast_zmod_val, hl0]
    have hdvd_mul : (M / D) * D ∣ l.val * D := by
      rw [Nat.div_mul_cancel hD]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast0
    obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_right hD_pos).mp hdvd_mul
    refine ⟨l, mem_grid_iff.mpr ⟨(q : ZMod M), ?_⟩, rfl⟩
    rw [zero_add, ← natCast_zmod_val l, hq, Nat.cast_mul]
  · rintro ⟨l', hl', heq⟩ h hh
    obtain rfl : l' = l := (stdAddCharEquiv M).toEmbedding.injective heq
    obtain ⟨y, hy⟩ := mem_grid_iff.mp hl'
    rw [zero_add] at hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
    rw [stdAddCharEquiv_apply_mul, zsmul_eq_mul, hy]
    have hmul0 : ((M / D : ℕ) : ZMod M) * y * ((k : ZMod M) * (D : ZMod M)) = 0 := by
      calc ((M / D : ℕ) : ZMod M) * y * ((k : ZMod M) * (D : ZMod M))
          = y * (k : ZMod M) * (((M / D) * D : ℕ) : ZMod M) := by push_cast; ring
        _ = 0 := by rw [Nat.div_mul_cancel hD, ZMod.natCast_self, mul_zero]
    rw [hmul0, AddChar.map_zero_eq_one]

/-- If $D \mid M$ (`[NeZero M]`) and $A \oplus D\mathbb{Z}/M\mathbb{Z} = \mathbb{Z}/M\mathbb{Z}$
(`ZMod.IsTiling A (ZMod.grid 0 D)`), then $(M / D)\mathbb{Z}/M\mathbb{Z}$ (`ZMod.grid 0 (M / D)`)
is a cyclic spectrum of $A$ in `ZMod M`. -/
theorem isCyclicSpectrum_grid_div_of_isTiling_grid {M : ℕ} [NeZero M] {D : ℕ} (hD : D ∣ M)
    {A : Finset (ZMod M)} (h : IsTiling A (grid 0 D)) :
    IsCyclicSpectrum A (grid 0 (M / D)) := by
  have hcomp : AddSubgroup.IsComplement (A : Set (ZMod M))
      (AddSubgroup.zmultiples (D : ZMod M) : Set (ZMod M)) := by
    rw [← coe_grid_zero]
    exact (isTiling_iff_isComplement A (grid 0 D)).mp h
  have hchar := AddCommGroup.isCharSpectrum_annihilatorFinset_of_isComplement hcomp
  rw [annihilatorFinset_zmultiples_natCast hD] at hchar
  exact isCyclicSpectrum_iff_isCharSpectrum.mpr hchar

/-- If $p$ is a prime dividing $N$ (`[NeZero N]`) and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ satisfies
$|A| = p$ and $\Phi_p(X) \mid A(X)$ in $\mathbb{Z}[X]$, then $A$ tiles $\mathbb{Z}/N\mathbb{Z}$
with canonical subgroup complement `ZMod.grid 0 p`. -/
theorem isTiling_grid_of_cyclotomic_prime_dvd_of_card_eq {N p : ℕ} [NeZero N] (hp : p.Prime)
    (hpN : p ∣ N) {A : Finset (ZMod N)} (hcard : A.card = p)
    (hdvd : Polynomial.cyclotomic p ℤ ∣ setMaskPoly A) : IsTiling A (grid 0 p) := by
  rw [isTiling_iff_existsUnique]
  intro x
  have hinter : (A ∩ grid x p).card = 1 := by
    rw [card_inter_grid_eq_div_of_cyclotomic_prime_dvd hp hpN hdvd x, hcard,
      Nat.div_self hp.pos]
  obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hinter
  have ha₀_mem : a₀ ∈ A ∩ grid x p := ha₀_eq ▸ Finset.mem_singleton_self a₀
  rcases Finset.mem_inter.mp ha₀_mem with ⟨ha₀A, ha₀G⟩
  obtain ⟨y₀, hy₀⟩ := mem_grid_iff.mp ha₀G
  have hb₀ : x - a₀ ∈ grid 0 p := mem_grid_iff.mpr ⟨-y₀, by rw [hy₀]; ring⟩
  refine ⟨(a₀, x - a₀), ⟨Finset.mem_product.mpr ⟨ha₀A, hb₀⟩, add_sub_cancel a₀ x⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨hab, hsum⟩
  rcases Finset.mem_product.mp hab with ⟨haA, hbG⟩
  obtain ⟨y, hy⟩ := mem_grid_iff.mp hbG
  have haG : a ∈ grid x p := mem_grid_iff.mpr ⟨-y, by rw [← hsum, hy]; ring⟩
  have ha_eq : a = a₀ := Finset.mem_singleton.mp (ha₀_eq ▸ Finset.mem_inter.mpr ⟨haA, haG⟩)
  have hb_eq : b = x - a₀ := by rw [← ha_eq, ← hsum, add_sub_cancel_left]
  exact Prod.ext ha_eq hb_eq

end SubgroupGridBridge

/-! ### Square-Free Subgroup-Complement and Tile-to-Spectral Theorem -/

section SquarefreeTileToSpectral

/-- **Square-Free Subgroup-Complement Theorem (`ZMod.IsTiling` form; Łaba–Meyerowitz; Shi, 2019)**:
if $M$ is square-free (`[NeZero M]`) and $A \oplus B = \mathbb{Z}/M\mathbb{Z}$, then the subgroup
$|A|\mathbb{Z}/M\mathbb{Z}$ (`ZMod.grid 0 A.card`) is a canonical tiling complement of $A$. -/
theorem IsTiling.grid_card_of_squarefree {M : ℕ} [NeZero M] (hM : Squarefree M)
    {A B : Finset (ZMod M)} (h : IsTiling A B) : IsTiling A (grid 0 A.card) := by
  have hmul : A.card * B.card = M := h.card_mul_card
  have hdvd : A.card ∣ M := ⟨B.card, hmul.symm⟩
  have hcop : Nat.Coprime A.card B.card := by
    refine Nat.isUnit_iff.mp (hM (Nat.gcd A.card B.card) ?_)
    exact (mul_dvd_mul (Nat.gcd_dvd_left A.card B.card)
      (Nat.gcd_dvd_right A.card B.card)).trans ⟨1, by rw [hmul, mul_one]⟩
  have htil_dil : IsTiling A (dilateSetNat A.card B) := h.dilateSetNat_right hcop
  have hcard_dil : (dilateSetNat A.card B).card = B.card := h.symm.card_dilateSetNat hcop
  have hdiv : M / A.card = B.card := by
    have hdiv0 := congrArg (· / A.card) hmul.symm
    rwa [Nat.mul_div_right _ h.nonempty_left.card_pos] at hdiv0
  have hcard_grid : (grid (0 : ZMod M) A.card).card = B.card := by
    rw [card_grid 0 hdvd, hdiv]
  have heq : dilateSetNat A.card B = grid 0 A.card :=
    Finset.eq_of_subset_of_card_le (dilateSetNat_subset_grid A.card B)
      (by rw [hcard_grid, hcard_dil])
  rwa [heq] at htil_dil

/-- **Square-Free Subgroup-Complement Theorem (`ZMod.grid` form)**: for a square-free modulus $M$
(`[NeZero M]`), every translational tile $A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfies
`ZMod.IsTiling A (ZMod.grid 0 A.card)`. -/
theorem isTiling_grid_card_of_squarefree {M : ℕ} [NeZero M] (hM : Squarefree M)
    {A : Finset (ZMod M)} (hA : AddCommGroup.IsTranslationalTile A) :
    IsTiling A (grid 0 A.card) := by
  obtain ⟨B, hB⟩ := isTranslationalTile_iff_exists_isTiling.mp hA
  exact IsTiling.grid_card_of_squarefree hM hB

/-- **Square-Free Subgroup-Complement Theorem (`AddSubgroup.zmultiples` form)**: for any square-free
natural number $M$, every translational tile $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is a set-theoretic
complement (`AddSubgroup.IsComplement`) of the cyclic subgroup
`AddSubgroup.zmultiples (A.card : ZMod M)`. -/
theorem isComplement_zmultiples_card_of_squarefree {M : ℕ} (hM : Squarefree M)
    {A : Finset (ZMod M)} (hA : AddCommGroup.IsTranslationalTile A) :
    AddSubgroup.IsComplement (A : Set (ZMod M))
      (AddSubgroup.zmultiples (A.card : ZMod M) : Set (ZMod M)) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  rw [← coe_grid_zero]
  exact (isTiling_iff_isComplement A (grid 0 A.card)).mp (isTiling_grid_card_of_squarefree hM hA)

/-- **Square-Free Canonical Cyclic Spectrum Theorem**: for a square-free modulus $M$ (`[NeZero M]`)
and any translational tile $A \subseteq \mathbb{Z}/M\mathbb{Z}$, the subgroup
$(M / |A|)\mathbb{Z}/M\mathbb{Z}$ (`ZMod.grid 0 (M / A.card)`) is a cyclic spectrum of $A$. -/
theorem isCyclicSpectrum_grid_div_card_of_squarefree {M : ℕ} [NeZero M] (hM : Squarefree M)
    {A : Finset (ZMod M)} (hA : AddCommGroup.IsTranslationalTile A) :
    IsCyclicSpectrum A (grid 0 (M / A.card)) := by
  have hdvd : A.card ∣ M := by simpa [ZMod.card] using hA.card_dvd
  exact isCyclicSpectrum_grid_div_of_isTiling_grid hdvd (isTiling_grid_card_of_squarefree hM hA)

/-- **Square-Free Tile-to-Spectral Theorem (Łaba–Meyerowitz; Shi, 2019)**: for every square-free
natural number $M$, the tile-to-spectral property `AddCommGroup.TileToSpectral (ZMod M)` holds
unconditionally. -/
theorem tileToSpectral_of_squarefree {M : ℕ} (hM : Squarefree M) :
    AddCommGroup.TileToSpectral (ZMod M) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  exact AddCommGroup.tileToSpectral_iff.mpr fun _ hA ↦
    AddCommGroup.isSpectralSet_of_isComplement_addSubgroup
      (isComplement_zmultiples_card_of_squarefree hM hA)

end SquarefreeTileToSpectral

/-! ### Prime-Order Fuglede Theorem (Łaba, 2002) -/

section PrimeOrderFuglede

/-- For every prime $p$, the tile-to-spectral property `AddCommGroup.TileToSpectral (ZMod p)` holds
unconditionally. -/
theorem tileToSpectral_of_prime {p : ℕ} (hp : p.Prime) :
    AddCommGroup.TileToSpectral (ZMod p) :=
  tileToSpectral_of_squarefree hp.squarefree

/-- **Łaba's Prime-Order Spectral-to-Tile Theorem (2002)**: for every prime $p$, every spectral
subset of $\mathbb{Z}/p\mathbb{Z}$ is a translational tile. -/
theorem spectralToTile_of_prime {p : ℕ} (hp : p.Prime) :
    AddCommGroup.SpectralToTile (ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [AddCommGroup.spectralToTile_iff]
  intro A hA
  obtain ⟨Λ, hΛ⟩ := isSpectralSet_iff_exists_isCyclicSpectrum.mp hA
  have hpos : 0 < A.card := hΛ.nonempty_left.card_pos
  have hle : A.card ≤ p := by simpa [ZMod.card] using A.card_le_univ
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1.symm
    exact AddCommGroup.isTranslationalTile_singleton a
  · obtain ⟨l, hl, l', hl', hne⟩ := Finset.one_lt_card.mp (hΛ.card_eq ▸ hgt1)
    have hd_ne : l - l' ≠ 0 := sub_ne_zero.mpr hne
    have hd_pos : 0 < (l - l').val :=
      Nat.pos_of_ne_zero fun h0 ↦ hd_ne (ZMod.val_injective p (by simpa using h0))
    have hndvd : ¬ p ∣ (l - l').val := Nat.not_dvd_of_pos_of_lt hd_pos (ZMod.val_lt (l - l'))
    have hord : addOrderOf (l - l') = p := by
      rw [ZMod.addOrderOf_eq_div_gcd, (hp.coprime_iff_not_dvd.mpr hndvd).symm.gcd_eq_one,
        Nat.div_one]
    have hcyc := hΛ.cyclotomic_addOrderOf_sub_dvd_left hl hl' hne
    rw [hord] at hcyc
    have hp_dvd : p ∣ A.card := prime_dvd_card_of_cyclotomic_prime_dvd hp hcyc
    have hcard_p : A.card = p := le_antisymm hle (Nat.le_of_dvd hpos hp_dvd)
    have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by simpa [ZMod.card] using hcard_p)
    rw [hA_univ]
    exact AddCommGroup.isTranslationalTile_univ

/-- **Łaba's Prime-Order Fuglede Theorem (2002)**: for every prime $p$, Fuglede's conjecture holds
unconditionally on $\mathbb{Z}/p\mathbb{Z}$. -/
theorem fugledeConjectureOn_of_prime {p : ℕ} (hp : p.Prime) :
    AddCommGroup.FugledeConjectureOn (ZMod p) :=
  AddCommGroup.fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral.mpr
    ⟨spectralToTile_of_prime hp, tileToSpectral_of_prime hp⟩

/-- For prime $p$, a subset $A \subseteq \mathbb{Z}/p\mathbb{Z}$ is a translational tile if and only
if $|A| = 1$ or $|A| = p$. -/
theorem isTranslationalTile_iff_card_eq_one_or_card_eq_of_prime {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} :
    AddCommGroup.IsTranslationalTile A ↔ A.card = 1 ∨ A.card = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun hA ↦ hp.eq_one_or_self_of_dvd A.card (by simpa [ZMod.card] using hA.card_dvd), ?_⟩
  rintro (h1 | hp_card)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact AddCommGroup.isTranslationalTile_singleton a
  · rw [Finset.eq_univ_of_card A (by simpa [ZMod.card] using hp_card)]
    exact AddCommGroup.isTranslationalTile_univ

/-- For prime $p$, a subset $A \subseteq \mathbb{Z}/p\mathbb{Z}$ is a spectral set if and only if
$|A| = 1$ or $|A| = p$. -/
theorem isSpectralSet_iff_card_eq_one_or_card_eq_of_prime {p : ℕ} (hp : p.Prime)
    {A : Finset (ZMod p)} :
    AddCommGroup.IsSpectralSet A ↔ A.card = 1 ∨ A.card = p := by
  rw [AddCommGroup.fugledeConjectureOn_iff.mp (fugledeConjectureOn_of_prime hp) A,
    isTranslationalTile_iff_card_eq_one_or_card_eq_of_prime hp]

/-- For prime $p$ (`[NeZero p]`), a subset $A \subseteq \mathbb{Z}/p\mathbb{Z}$ is a translational
tile if and only if $|A| = 1$ (a singleton) or $A = \mathbb{Z}/p\mathbb{Z}$ (`Finset.univ`). -/
theorem isTranslationalTile_iff_card_eq_one_or_eq_univ_of_prime {p : ℕ} [NeZero p] (hp : p.Prime)
    {A : Finset (ZMod p)} :
    AddCommGroup.IsTranslationalTile A ↔ A.card = 1 ∨ A = Finset.univ := by
  rw [isTranslationalTile_iff_card_eq_one_or_card_eq_of_prime hp]
  refine or_congr_right ⟨fun h ↦ Finset.eq_univ_of_card A (by simpa [ZMod.card] using h),
    fun h ↦ by simp [h, ZMod.card]⟩

/-- For prime $p$ (`[NeZero p]`), a subset $A \subseteq \mathbb{Z}/p\mathbb{Z}$ is a spectral set
if and only if $|A| = 1$ (a singleton) or $A = \mathbb{Z}/p\mathbb{Z}$ (`Finset.univ`). -/
theorem isSpectralSet_iff_card_eq_one_or_eq_univ_of_prime {p : ℕ} [NeZero p] (hp : p.Prime)
    {A : Finset (ZMod p)} :
    AddCommGroup.IsSpectralSet A ↔ A.card = 1 ∨ A = Finset.univ := by
  rw [AddCommGroup.fugledeConjectureOn_iff.mp (fugledeConjectureOn_of_prime hp) A,
    isTranslationalTile_iff_card_eq_one_or_eq_univ_of_prime hp]

/-- Four-way equivalence for subsets $A \subseteq \mathbb{Z}/p\mathbb{Z}$ of prime order $p$:
being a translational tile, being a spectral set, satisfying $|A| = 1 \vee A = \mathrm{univ}$, and
satisfying $|A| = 1 \vee |A| = p$ are all equivalent. -/
theorem isSpectralSet_tfae_of_prime {p : ℕ} [NeZero p] (hp : p.Prime) (A : Finset (ZMod p)) :
    List.TFAE
      [AddCommGroup.IsTranslationalTile A,
       AddCommGroup.IsSpectralSet A,
       A.card = 1 ∨ A = Finset.univ,
       A.card = 1 ∨ A.card = p] := by
  tfae_have 1 ↔ 3 := isTranslationalTile_iff_card_eq_one_or_eq_univ_of_prime hp
  tfae_have 2 ↔ 3 := isSpectralSet_iff_card_eq_one_or_eq_univ_of_prime hp
  tfae_have 1 ↔ 4 := isTranslationalTile_iff_card_eq_one_or_card_eq_of_prime hp
  tfae_finish

end PrimeOrderFuglede

/-! ### Concrete Benchmarks on `ZMod 6` and Square-Free Sharpness on `ZMod 4` -/

section BenchmarksAndSharpness

private lemma squarefree_six : Squarefree (6 : ℕ) :=
  Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

/-- On $\mathbb{Z}/6\mathbb{Z}$, the non-coset consecutive pair $\{0, 1\}$ tiles
$\mathbb{Z}/6\mathbb{Z}$ with canonical subgroup complement $2\mathbb{Z}/6\mathbb{Z}$
(`ZMod.grid 0 2`). -/
theorem isTiling_pair_zero_one_grid_zmod_six :
    IsTiling ({0, 1} : Finset (ZMod 6)) (grid 0 2) := by
  rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide

/-- On $\mathbb{Z}/6\mathbb{Z}$, the non-coset consecutive triple $\{0, 1, 2\}$ tiles
$\mathbb{Z}/6\mathbb{Z}$ with canonical subgroup complement $3\mathbb{Z}/6\mathbb{Z}$
(`ZMod.grid 0 3`). -/
theorem isTiling_triple_grid_zmod_six :
    IsTiling ({0, 1, 2} : Finset (ZMod 6)) (grid 0 3) := by
  rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide

/-- On $\mathbb{Z}/6\mathbb{Z}$, $(\{0, 1\}, \{0, 3\})$ forms a cyclic spectral pair (with
$\{0, 3\} = 3\mathbb{Z}/6\mathbb{Z}$). -/
theorem isCyclicSpectrum_pair_zero_one_zmod_six :
    IsCyclicSpectrum ({0, 1} : Finset (ZMod 6)) ({0, 3} : Finset (ZMod 6)) := by
  have htil : AddCommGroup.IsTranslationalTile ({0, 1} : Finset (ZMod 6)) :=
    isTranslationalTile_iff_exists_isTiling.mpr ⟨grid 0 2, isTiling_pair_zero_one_grid_zmod_six⟩
  have hspec := isCyclicSpectrum_grid_div_card_of_squarefree squarefree_six htil
  have hgrid : grid (0 : ZMod 6) (6 / ({0, 1} : Finset (ZMod 6)).card) = {0, 3} := by decide
  rwa [hgrid] at hspec

/-- On $\mathbb{Z}/6\mathbb{Z}$, $(\{0, 1, 2\}, \{0, 2, 4\})$ forms a cyclic spectral pair (with
$\{0, 2, 4\} = 2\mathbb{Z}/6\mathbb{Z}$). -/
theorem isCyclicSpectrum_triple_zmod_six :
    IsCyclicSpectrum ({0, 1, 2} : Finset (ZMod 6)) ({0, 2, 4} : Finset (ZMod 6)) := by
  have htil : AddCommGroup.IsTranslationalTile ({0, 1, 2} : Finset (ZMod 6)) :=
    isTranslationalTile_iff_exists_isTiling.mpr ⟨grid 0 3, isTiling_triple_grid_zmod_six⟩
  have hspec := isCyclicSpectrum_grid_div_card_of_squarefree squarefree_six htil
  have hgrid : grid (0 : ZMod 6) (6 / ({0, 1, 2} : Finset (ZMod 6)).card) = {0, 2, 4} := by decide
  rwa [hgrid] at hspec

/-- On $\mathbb{Z}/6\mathbb{Z}$, the subgroup $3\mathbb{Z}/6\mathbb{Z} = \{0, 3\}$ tiles
$\mathbb{Z}/6\mathbb{Z}$ both with the subgroup $2\mathbb{Z}/6\mathbb{Z} = \{0, 2, 4\}$ and with the
non-subgroup interval $\{0, 1, 2\}$. -/
theorem isTiling_zero_three_zmod_six :
    IsTiling ({0, 3} : Finset (ZMod 6)) ({0, 2, 4} : Finset (ZMod 6)) ∧
      IsTiling ({0, 3} : Finset (ZMod 6)) ({0, 1, 2} : Finset (ZMod 6)) := by
  refine ⟨?_, ?_⟩ <;> (rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide)

/-- On $\mathbb{Z}/6\mathbb{Z}$, the subgroup $3\mathbb{Z}/6\mathbb{Z} = \{0, 3\}$ admits the
canonical subgroup cyclic spectrum $\{0, 3\}$. -/
theorem isCyclicSpectrum_zero_three_self_zmod_six :
    IsCyclicSpectrum ({0, 3} : Finset (ZMod 6)) ({0, 3} : Finset (ZMod 6)) := by
  have htil : AddCommGroup.IsTranslationalTile ({0, 3} : Finset (ZMod 6)) :=
    isTranslationalTile_iff_exists_isTiling.mpr ⟨{0, 2, 4}, isTiling_zero_three_zmod_six.1⟩
  have hspec := isCyclicSpectrum_grid_div_card_of_squarefree squarefree_six htil
  have hgrid : grid (0 : ZMod 6) (6 / ({0, 3} : Finset (ZMod 6)).card) = {0, 3} := by decide
  rwa [hgrid] at hspec

/-- On $\mathbb{Z}/6\mathbb{Z}$, the subgroup $3\mathbb{Z}/6\mathbb{Z} = \{0, 3\}$ also admits the
non-subgroup cyclic spectrum $\{0, 1\}$ by unitary Fourier submatrix symmetry. -/
theorem isCyclicSpectrum_zero_three_zero_one_zmod_six :
    IsCyclicSpectrum ({0, 3} : Finset (ZMod 6)) ({0, 1} : Finset (ZMod 6)) :=
  isCyclicSpectrum_pair_zero_one_zmod_six.symm

/-- The tile-to-spectral property holds unconditionally on $\mathbb{Z}/6\mathbb{Z}$. -/
theorem tileToSpectral_zmod_six : AddCommGroup.TileToSpectral (ZMod 6) :=
  tileToSpectral_of_squarefree squarefree_six

private lemma zmod_six_sub_eq_two_or_four :
    ∀ l l' : ZMod 6, l ≠ l' →
      ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2) l =
        ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2) l' →
      l - l' = 2 ∨ l - l' = 4 := by decide

private lemma zmod_six_div_gcd_cases :
    ∀ d : ZMod 6, d ≠ 0 →
      6 / Nat.gcd d.val 6 = 2 ∨ 6 / Nat.gcd d.val 6 = 3 ∨ 6 / Nat.gcd d.val 6 = 6 := by decide

private lemma zmod_six_eq_three_of_unit_mul :
    ∀ d u : ZMod 6, 6 / Nat.gcd d.val 6 = 6 → d * u ≠ 0 → (2 : ℕ) • (d * u) = 0 → u = 3 := by
  decide

private lemma zmod_six_pair_add_three_eq_vadd :
    ∀ a x : ZMod 6,
      x ∈ ({a, a + 3} : Finset (ZMod 6)) ↔ x ∈ a +ᵥ ({0, 3} : Finset (ZMod 6)) := by decide

private lemma exists_sub_addOrderOf_eq_three_of_three_le_card {Λ : Finset (ZMod 6)}
    (hΛ : 3 ≤ Λ.card) :
    ∃ l ∈ Λ, ∃ l' ∈ Λ, l ≠ l' ∧ addOrderOf (l - l') = 3 := by
  let f : ZMod 6 → ZMod 2 := ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2)
  have hlt : (Finset.univ : Finset (ZMod 2)).card < Λ.card := by
    have hc : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
    lia
  obtain ⟨l, hl, l', hl', hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ ↦ Finset.mem_univ (f x))
  refine ⟨l, hl, l', hl', hne, ?_⟩
  rcases zmod_six_sub_eq_two_or_four l l' hne hfeq with h2 | h4
  · rw [h2, ZMod.addOrderOf_eq_div_gcd]; decide
  · rw [h4, ZMod.addOrderOf_eq_div_gcd]; decide

private lemma isTranslationalTile_of_isCyclicSpectrum_card_two_zmod_six
    {A Λ : Finset (ZMod 6)} (hΛ : IsCyclicSpectrum A Λ) (hcard : A.card = 2) :
    AddCommGroup.IsTranslationalTile A := by
  have hcardΛ : A.card = Λ.card := hΛ.card_eq
  obtain ⟨l, hl, l', hl', hne⟩ := Finset.one_lt_card.mp (by lia : 1 < Λ.card)
  set d : ZMod 6 := l - l'
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hcyc : Polynomial.cyclotomic (addOrderOf d) ℤ ∣ setMaskPoly A :=
    hΛ.cyclotomic_addOrderOf_sub_dvd_left hl hl' hne
  have hord_cases : addOrderOf d = 2 ∨ addOrderOf d = 3 ∨ addOrderOf d = 6 := by
    rw [ZMod.addOrderOf_eq_div_gcd]
    exact zmod_six_div_gcd_cases d hd_ne
  rcases hord_cases with hord2 | hord3 | hord6
  · rw [hord2] at hcyc
    exact isTranslationalTile_iff_exists_isTiling.mpr
      ⟨grid 0 2, isTiling_grid_of_cyclotomic_prime_dvd_of_card_eq Nat.prime_two ⟨3, rfl⟩ hcard hcyc⟩
  · rw [hord3] at hcyc
    have h3 : 3 ∣ A.card := prime_dvd_card_of_cyclotomic_prime_dvd Nat.prime_three hcyc
    lia
  · obtain ⟨a₁, a₂, ha_ne, rfl⟩ := Finset.card_eq_two.mp hcard
    have hsum := hΛ.sum_stdAddChar_sub_mul_eq_zero hl hl' hne
    rw [Finset.sum_pair ha_ne] at hsum
    have hprod : stdAddChar (d * a₁) * (1 + stdAddChar (d * (a₂ - a₁))) = 0 := by
      calc stdAddChar (d * a₁) * (1 + stdAddChar (d * (a₂ - a₁)))
          = stdAddChar (d * a₁) + stdAddChar (d * a₁ + d * (a₂ - a₁)) := by
              rw [mul_add, mul_one, AddChar.map_add_eq_mul]
        _ = stdAddChar (d * a₁) + stdAddChar (d * a₂) := by
              congr 2; ring
        _ = 0 := hsum
    have hchar_neg : stdAddChar (d * (a₂ - a₁)) = -1 :=
      eq_neg_of_add_eq_zero_right
        ((mul_eq_zero.mp hprod).resolve_left (stdAddChar.val_isUnit (d * a₁)).ne_zero)
    have hprod_ne_zero : d * (a₂ - a₁) ≠ 0 := fun h0 ↦ by
      rw [h0, AddChar.map_zero_eq_one] at hchar_neg
      norm_num at hchar_neg
    have htwo_nsmul : (2 : ℕ) • (d * (a₂ - a₁)) = 0 := by
      apply injective_stdAddChar
      rw [AddChar.map_nsmul_eq_pow, hchar_neg, AddChar.map_zero_eq_one]
      norm_num
    have hd_unit : 6 / Nat.gcd d.val 6 = 6 := by rwa [← ZMod.addOrderOf_eq_div_gcd]
    have hdiff_three : a₂ - a₁ = 3 :=
      zmod_six_eq_three_of_unit_mul d (a₂ - a₁) hd_unit hprod_ne_zero htwo_nsmul
    have hvadd_eq : ({a₁, a₂} : Finset (ZMod 6)) = a₁ +ᵥ ({0, 3} : Finset (ZMod 6)) := by
      rw [eq_add_of_sub_eq' hdiff_three]
      ext x
      exact zmod_six_pair_add_three_eq_vadd a₁ x
    rw [hvadd_eq]
    exact (isTranslationalTile_iff_exists_isTiling.mpr
      ⟨{0, 2, 4}, isTiling_zero_three_zmod_six.1⟩).vadd a₁

/-- The spectral-to-tile property holds unconditionally on $\mathbb{Z}/6\mathbb{Z}$. -/
theorem spectralToTile_zmod_six : AddCommGroup.SpectralToTile (ZMod 6) := by
  rw [AddCommGroup.spectralToTile_iff]
  intro A hA
  obtain ⟨Λ, hΛ⟩ := isSpectralSet_iff_exists_isCyclicSpectrum.mp hA
  have hpos : 0 < A.card := hΛ.nonempty_left.card_pos
  have hle : A.card ≤ 6 := by simpa [ZMod.card] using A.card_le_univ
  have hcardΛ : Λ.card = A.card := hΛ.card_eq.symm
  by_cases hge3 : 3 ≤ A.card
  · obtain ⟨l, hl, l', hl', hne, hord3⟩ :=
      exists_sub_addOrderOf_eq_three_of_three_le_card (hcardΛ ▸ hge3)
    have hcyc3 : Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly A :=
      hord3 ▸ hΛ.cyclotomic_addOrderOf_sub_dvd_left hl hl' hne
    have h3dvd : 3 ∣ A.card := prime_dvd_card_of_cyclotomic_prime_dvd Nat.prime_three hcyc3
    have hcases : A.card = 3 ∨ A.card = 6 := by lia
    rcases hcases with hcard3 | hcard6
    · exact isTranslationalTile_iff_exists_isTiling.mpr
        ⟨grid 0 3, isTiling_grid_of_cyclotomic_prime_dvd_of_card_eq Nat.prime_three ⟨2, rfl⟩
          hcard3 hcyc3⟩
    · rw [Finset.eq_univ_of_card A (by simpa [ZMod.card] using hcard6)]
      exact AddCommGroup.isTranslationalTile_univ
  · have hcases : A.card = 1 ∨ A.card = 2 := by lia
    rcases hcases with hcard1 | hcard2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact AddCommGroup.isTranslationalTile_singleton a
    · exact isTranslationalTile_of_isCyclicSpectrum_card_two_zmod_six hΛ hcard2

/-- Fuglede's conjecture holds unconditionally on $\mathbb{Z}/6\mathbb{Z}$ ($6 = 2 \cdot 3$, the
smallest composite square-free cyclic order). -/
theorem fugledeConjectureOn_zmod_six : AddCommGroup.FugledeConjectureOn (ZMod 6) :=
  AddCommGroup.fugledeConjectureOn_iff_spectralToTile_and_tileToSpectral.mpr
    ⟨spectralToTile_zmod_six, tileToSpectral_zmod_six⟩

/-- Negative benchmark on $\mathbb{Z}/6\mathbb{Z}$: the $4$-element subset $\{0, 1, 2, 3\}$ (with
$4 \nmid 6$) is neither a spectral set nor a translational tile. -/
theorem not_isSpectralSet_and_not_isTranslationalTile_four_zmod_six :
    ¬ AddCommGroup.IsSpectralSet ({0, 1, 2, 3} : Finset (ZMod 6)) ∧
      ¬ AddCommGroup.IsTranslationalTile ({0, 1, 2, 3} : Finset (ZMod 6)) := by
  have hnot_tile : ¬ AddCommGroup.IsTranslationalTile ({0, 1, 2, 3} : Finset (ZMod 6)) :=
    fun h ↦ absurd h.card_dvd (by decide)
  exact ⟨fun hspec ↦ hnot_tile (AddCommGroup.spectralToTile_iff.mp spectralToTile_zmod_six _ hspec),
    hnot_tile⟩

/-- **Sharpness of the square-free hypothesis on $\mathbb{Z}/4\mathbb{Z}$**: $4 = 2^2$ is not
square-free, and the subgroup $A = \{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$ tiles
$\mathbb{Z}/4\mathbb{Z}$ with $\{0, 1\}$ and admits cyclic spectrum $\{0, 1\}$, yet neither admits
$|A|\mathbb{Z}/4\mathbb{Z} = 2\mathbb{Z}/4\mathbb{Z}$ (`ZMod.grid 0 2` /
`AddSubgroup.zmultiples (2 : ZMod 4)`) as a tiling complement nor admits
$(4 / |A|)\mathbb{Z}/4\mathbb{Z}$ (`ZMod.grid 0 (4 / 2)`) as a cyclic spectrum. -/
theorem zmod_four_squarefree_sharpness :
    ¬ Squarefree (4 : ℕ) ∧
      IsTiling ({0, 2} : Finset (ZMod 4)) ({0, 1} : Finset (ZMod 4)) ∧
      IsCyclicSpectrum ({0, 2} : Finset (ZMod 4)) ({0, 1} : Finset (ZMod 4)) ∧
      ¬ IsTiling ({0, 2} : Finset (ZMod 4)) (grid 0 2) ∧
      ¬ AddSubgroup.IsComplement
          ((({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)))
          (AddSubgroup.zmultiples (2 : ZMod 4) : Set (ZMod 4)) ∧
      ¬ IsCyclicSpectrum ({0, 2} : Finset (ZMod 4)) (grid 0 (4 / 2)) := by
  have hnot_sq : ¬ Squarefree (4 : ℕ) :=
    fun h4 ↦ absurd (Nat.isUnit_iff.mp (h4 2 ⟨1, by norm_num⟩)) (by decide)
  have htil01 : IsTiling ({0, 2} : Finset (ZMod 4)) ({0, 1} : Finset (ZMod 4)) := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hspec01 : IsCyclicSpectrum ({0, 2} : Finset (ZMod 4)) ({0, 1} : Finset (ZMod 4)) := by
    have hgrid2 : grid (0 : ZMod 4) 2 = {0, 2} := by decide
    have htil_rev : IsTiling ({0, 1} : Finset (ZMod 4)) (grid 0 2) := by
      rw [hgrid2]; exact htil01.symm
    have hspec_rev := isCyclicSpectrum_grid_div_of_isTiling_grid (⟨2, rfl⟩ : 2 ∣ 4) htil_rev
    have hgrid_div : grid (0 : ZMod 4) (4 / 2) = {0, 2} := by decide
    rw [hgrid_div] at hspec_rev
    exact hspec_rev.symm
  have hnot_til : ¬ IsTiling ({0, 2} : Finset (ZMod 4)) (grid 0 2) := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hnot_comp : ¬ AddSubgroup.IsComplement
      ((({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)))
      (AddSubgroup.zmultiples (2 : ZMod 4) : Set (ZMod 4)) := by
    rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, ← coe_grid_zero,
      ← isTiling_iff_isComplement]
    exact hnot_til
  have hnot_spec : ¬ IsCyclicSpectrum ({0, 2} : Finset (ZMod 4)) (grid 0 (4 / 2)) := by
    intro hspec
    have hgrid_div : grid (0 : ZMod 4) (4 / 2) = {0, 2} := by decide
    rw [hgrid_div] at hspec
    have hsum := hspec.sum_stdAddChar_sub_mul_eq_zero
      (by decide : (2 : ZMod 4) ∈ ({0, 2} : Finset (ZMod 4)))
      (by decide : (0 : ZMod 4) ∈ ({0, 2} : Finset (ZMod 4)))
      (by decide : (2 : ZMod 4) ≠ 0)
    rw [Finset.sum_pair (by decide : (0 : ZMod 4) ≠ 2),
      show ((2 : ZMod 4) - 0) * 0 = 0 by decide,
      show ((2 : ZMod 4) - 0) * 2 = 0 by decide,
      AddChar.map_zero_eq_one] at hsum
    norm_num at hsum
  exact ⟨hnot_sq, htil01, hspec01, hnot_til, hnot_comp, hnot_spec⟩

end BenchmarksAndSharpness

end ZMod

end PaperLib
