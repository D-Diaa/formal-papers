module

public import PaperLib.NumberTheory.Cyclotomic.UnitRootSum

import PaperLib.NumberTheory.Cyclotomic.QuadraticPeriod

/-!
# Scaled Prime-Power Residue Strata and Composite Translation Intersections

This module defines the prime-power scaling map $\sigma_{p, s, i}(x) = p^i \widetilde{x} \bmod p^s$
(`ZMod.primePowScale`, `ZMod.primePowScaleAddHom`) and the level-$i$ scaled unit, quadratic residue,
and quadratic nonresidue strata $U_{p, s}^{(i)}$, $R_{p, s}^{(i)}$, $N_{p, s}^{(i)} \subseteq
\mathbb{Z}/p^s\mathbb{Z}$, establishing the valuation partition $\bigsqcup_{i=0}^s U_{p, s}^{(i)}$,
all unit and $p \equiv 3 \pmod 4$ quadratic strata translation-intersection formulas across equal,
higher, and lower valuations, and the Chinese Remainder additive isomorphism `ZMod.crtAddEquiv`
factoring translated Cartesian intersections in $\mathbb{Z}/(m_1 m_2)\mathbb{Z}$.

## Main declarations

- `ZMod.primePowScale`, `ZMod.primePowScaleAddHom`, `ZMod.scaledUnits`, `ZMod.scaledQuadResidues`,
  `ZMod.scaledQuadNonresidues`: scaling maps and level-$i$ prime-power residue strata.
- `ZMod.pairwiseDisjoint_scaledUnits`, `ZMod.biUnion_range_succ_scaledUnits`: valuation partition of
  $\mathbb{Z}/p^s\mathbb{Z}$.
- `ZMod.card_vadd_scaledUnits_inter_eq_ite`, `ZMod.card_vadd_scaledUnits_inter_of_lt`,
  `ZMod.card_vadd_scaledUnits_inter_of_gt`: unit-stratum translation intersections.
- `ZMod.card_vadd_scaledQuadResidues_inter_scaledQuadResidues`,
  `ZMod.card_vadd_scaledQuadResidues_inter_scaledQuadNonresidues`,
  `ZMod.disjoint_vadd_scaledQuadResidues_scaledUnits_of_lt`,
  `ZMod.scaledUnits_subset_vadd_scaledQuadNonresidues_of_lt`: quadratic-stratum intersections,
  disjointness, and containment when $p \equiv 3 \pmod 4$.
- `ZMod.crtAddEquiv`, `ZMod.card_vadd_image_crtAddEquiv_inter`: CRT additive isomorphism and
  Cartesian translation-intersection factorization.
-/

public section

open scoped Finset Pointwise

namespace ZMod

section ScaledStrataDefs

/-- The prime-power scaling map $\sigma_{p, s, i} : \mathbb{Z}/p^{s - i}\mathbb{Z} \to
\mathbb{Z}/p^s\mathbb{Z}$ sending $x$ to $p^i \widetilde{x} \bmod p^s$. -/
def primePowScale (p s i : ℕ) (x : ZMod (p ^ (s - i))) : ZMod (p ^ s) :=
  ((p ^ i * x.val : ℕ) : ZMod (p ^ s))

/-- Definitional unfolding of `ZMod.primePowScale`. -/
lemma primePowScale_def (p s i : ℕ) (x : ZMod (p ^ (s - i))) :
    primePowScale p s i x = ((p ^ i * x.val : ℕ) : ZMod (p ^ s)) := by rfl

/-- `ZMod.primePowScale p s i` maps $0$ to $0$. -/
@[simp, grind =]
theorem primePowScale_zero (p s i : ℕ) : primePowScale p s i 0 = 0 := by
  rw [primePowScale_def, val_zero, mul_zero, Nat.cast_zero]

/-- At scale $i = 0$ with $p \ne 0$, `ZMod.primePowScale p s 0` is the identity on
$\mathbb{Z}/p^s\mathbb{Z}$. -/
@[simp, grind =]
theorem primePowScale_zero_scale (p s : ℕ) [NeZero p] (x : ZMod (p ^ (s - 0))) :
    primePowScale p s 0 x = x := by
  rw [primePowScale_def, pow_zero, one_mul, natCast_zmod_val]

/-- For $p \ne 0$ and $0 \le i \le s$, $\widetilde{\sigma_{p, s, i}(x)} = p^i \widetilde{x}$. -/
theorem val_primePowScale {p s i : ℕ} [NeZero p] (hi : i ≤ s) (x : ZMod (p ^ (s - i))) :
    (primePowScale p s i x).val = p ^ i * x.val := by
  have hlt : p ^ i * x.val < p ^ s := by
    calc p ^ i * x.val < p ^ i * p ^ (s - i) :=
          Nat.mul_lt_mul_of_pos_left x.val_lt (Nat.pow_pos (NeZero.pos p))
      _ = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [primePowScale_def, val_natCast_of_lt hlt]

/-- For $p \ne 0$ and $0 \le i \le s$, `ZMod.primePowScale p s i` is injective. -/
theorem primePowScale_injective {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    Function.Injective (primePowScale p s i) := fun _ _ h ↦
  val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (NeZero.pos p))
    ((val_primePowScale hi _).symm.trans ((congr_arg ZMod.val h).trans (val_primePowScale hi _))))

private lemma primePowScale_add {p s i : ℕ} [NeZero p] (hi : i ≤ s) (x y : ZMod (p ^ (s - i))) :
    primePowScale p s i (x + y) = primePowScale p s i x + primePowScale p s i y := by
  rw [primePowScale_def, primePowScale_def, primePowScale_def, val_add, ← Nat.cast_add, ← mul_add]
  have hps : p ^ i * p ^ (s - i) = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hi]
  have hmod : p ^ i * (x.val + y.val) =
      p ^ i * ((x.val + y.val) % p ^ (s - i)) + p ^ s * ((x.val + y.val) / p ^ (s - i)) := by
    conv_lhs => rw [← Nat.mod_add_div (x.val + y.val) (p ^ (s - i))]
    rw [mul_add, ← mul_assoc, hps]
  have hz : ((p ^ s * ((x.val + y.val) / p ^ (s - i)) : ℕ) : ZMod (p ^ s)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
  rw [hmod, Nat.cast_add, hz, add_zero]

/-- Bundled additive monoid homomorphism $\sigma_{p, s, i} : \mathbb{Z}/p^{s - i}\mathbb{Z} \to+
\mathbb{Z}/p^s\mathbb{Z}$ for $p \ne 0$ and $i \le s$. -/
def primePowScaleAddHom {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    ZMod (p ^ (s - i)) →+ ZMod (p ^ s) where
  toFun := primePowScale p s i
  map_zero' := primePowScale_zero p s i
  map_add' := primePowScale_add hi

/-- Evaluation of `ZMod.primePowScaleAddHom` agrees with `ZMod.primePowScale`. -/
@[simp, grind =]
lemma primePowScaleAddHom_apply {p s i : ℕ} [NeZero p] (hi : i ≤ s) (x : ZMod (p ^ (s - i))) :
    primePowScaleAddHom hi x = primePowScale p s i x := by rfl

/-- `ZMod.primePowScaleAddHom` is injective for $p \ne 0$ and $i \le s$. -/
theorem primePowScaleAddHom_injective {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    Function.Injective (primePowScaleAddHom (p := p) hi) :=
  primePowScale_injective hi

/-- For $p \ne 0$ and $i \le s$, the range of `ZMod.primePowScaleAddHom` consists of those
$z \in \mathbb{Z}/p^s\mathbb{Z}$ with $p^i \mid \widetilde{z}$. -/
theorem range_primePowScaleAddHom {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    Set.range (primePowScaleAddHom (p := p) hi) = {z : ZMod (p ^ s) | p ^ i ∣ z.val} := by
  ext z
  simp only [Set.mem_range, primePowScaleAddHom_apply, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rw [val_primePowScale hi]; exact dvd_mul_right (p ^ i) x.val
  · rintro ⟨k, hk⟩
    have hps : p ^ i * p ^ (s - i) = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hi]
    have hk_lt : k < p ^ (s - i) := Nat.lt_of_mul_lt_mul_left (hps.symm ▸ hk ▸ z.val_lt)
    exact ⟨(k : ZMod (p ^ (s - i))), val_injective _ <| by
      rw [val_primePowScale hi, val_natCast_of_lt hk_lt, hk]⟩

/-- Finset form of `ZMod.range_primePowScaleAddHom`: the image of `Finset.univ` under
`ZMod.primePowScale p s i` ($i \le s$) is `{z | p ^ i ∣ z.val}`. -/
theorem image_univ_primePowScale {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    Finset.univ.image (primePowScale p s i) =
      Finset.univ.filter (fun z : ZMod (p ^ s) ↦ p ^ i ∣ z.val) := by
  ext z
  have hmem := Set.ext_iff.mp (range_primePowScaleAddHom (p := p) hi) z
  simpa [Finset.mem_image, Finset.mem_filter, Set.mem_range] using hmem

/-- The level-$i$ **scaled unit stratum** $U_{p, s}^{(i)} = \sigma_{p, s, i}(U_{p^{s - i}})$ in
$\mathbb{Z}/p^s\mathbb{Z}$. -/
def scaledUnits (p : ℕ) [NeZero p] (s i : ℕ) : Finset (ZMod (p ^ s)) :=
  (unitFinset (p ^ (s - i))).image (primePowScale p s i)

/-- The level-$i$ **scaled unit quadratic residue stratum**
$R_{p, s}^{(i)} = \sigma_{p, s, i}(R_{p^{s - i}})$ in $\mathbb{Z}/p^s\mathbb{Z}$. -/
def scaledQuadResidues (p : ℕ) [NeZero p] (s i : ℕ) : Finset (ZMod (p ^ s)) :=
  (quadResidues (p ^ (s - i))).image (primePowScale p s i)

/-- The level-$i$ **scaled unit quadratic nonresidue stratum**
$N_{p, s}^{(i)} = \sigma_{p, s, i}(N_{p^{s - i}})$ in $\mathbb{Z}/p^s\mathbb{Z}$. -/
def scaledQuadNonresidues (p : ℕ) [NeZero p] (s i : ℕ) : Finset (ZMod (p ^ s)) :=
  (quadNonresidues (p ^ (s - i))).image (primePowScale p s i)

/-- Definitional unfolding of `ZMod.scaledUnits`. -/
lemma scaledUnits_def (p : ℕ) [NeZero p] (s i : ℕ) :
    scaledUnits p s i = (unitFinset (p ^ (s - i))).image (primePowScale p s i) := by rfl

/-- Definitional unfolding of `ZMod.scaledQuadResidues`. -/
lemma scaledQuadResidues_def (p : ℕ) [NeZero p] (s i : ℕ) :
    scaledQuadResidues p s i = (quadResidues (p ^ (s - i))).image (primePowScale p s i) := by rfl

/-- Definitional unfolding of `ZMod.scaledQuadNonresidues`. -/
lemma scaledQuadNonresidues_def (p : ℕ) [NeZero p] (s i : ℕ) :
    scaledQuadNonresidues p s i =
      (quadNonresidues (p ^ (s - i))).image (primePowScale p s i) := by rfl

/-- Membership characterization for `ZMod.scaledUnits`. -/
theorem mem_scaledUnits {p s i : ℕ} [NeZero p] {z : ZMod (p ^ s)} :
    z ∈ scaledUnits p s i ↔ ∃ x ∈ unitFinset (p ^ (s - i)), primePowScale p s i x = z :=
  Finset.mem_image

/-- Membership characterization for `ZMod.scaledQuadResidues`. -/
theorem mem_scaledQuadResidues {p s i : ℕ} [NeZero p] {z : ZMod (p ^ s)} :
    z ∈ scaledQuadResidues p s i ↔
      ∃ x ∈ quadResidues (p ^ (s - i)), primePowScale p s i x = z := Finset.mem_image

/-- Membership characterization for `ZMod.scaledQuadNonresidues`. -/
theorem mem_scaledQuadNonresidues {p s i : ℕ} [NeZero p] {z : ZMod (p ^ s)} :
    z ∈ scaledQuadNonresidues p s i ↔
      ∃ x ∈ quadNonresidues (p ^ (s - i)), primePowScale p s i x = z := Finset.mem_image

/-- At valuation level $i = 0$, `ZMod.scaledUnits p s 0` equals `ZMod.unitFinset (p ^ s)`. -/
@[simp, grind =]
theorem scaledUnits_zero (p : ℕ) [NeZero p] (s : ℕ) : scaledUnits p s 0 = unitFinset (p ^ s) := by
  ext z; simp [scaledUnits_def]

/-- At valuation level $i = 0$, `ZMod.scaledQuadResidues p s 0` equals
`ZMod.quadResidues (p ^ s)`. -/
@[simp, grind =]
theorem scaledQuadResidues_zero (p : ℕ) [NeZero p] (s : ℕ) :
    scaledQuadResidues p s 0 = quadResidues (p ^ s) := by ext z; simp [scaledQuadResidues_def]

/-- At valuation level $i = 0$, `ZMod.scaledQuadNonresidues p s 0` equals
`ZMod.quadNonresidues (p ^ s)`. -/
@[simp, grind =]
theorem scaledQuadNonresidues_zero (p : ℕ) [NeZero p] (s : ℕ) :
    scaledQuadNonresidues p s 0 = quadNonresidues (p ^ s) := by
  ext z; simp [scaledQuadNonresidues_def]

private lemma subsingleton_zmod_pow_sub_self (p s : ℕ) : Subsingleton (ZMod (p ^ (s - s))) := by
  rw [Nat.sub_self, pow_zero]; infer_instance

/-- At top valuation level $i = s$, $U_{p, s}^{(s)} = \{0\}$. -/
@[simp, grind =]
theorem scaledUnits_self (p : ℕ) [NeZero p] (s : ℕ) : scaledUnits p s s = {0} := by
  have := subsingleton_zmod_pow_sub_self p s
  ext z; rw [mem_scaledUnits, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, mem_unitFinset.mpr
    (Subsingleton.elim (0 : ZMod (p ^ (s - s))) 1 ▸ isUnit_one), primePowScale_zero p s s⟩⟩
  rintro ⟨x, -, rfl⟩; rw [Subsingleton.elim x 0, primePowScale_zero]

/-- At top valuation level $i = s$, $R_{p, s}^{(s)} = \{0\}$. -/
@[simp, grind =]
theorem scaledQuadResidues_self (p : ℕ) [NeZero p] (s : ℕ) : scaledQuadResidues p s s = {0} := by
  have := subsingleton_zmod_pow_sub_self p s
  ext z; rw [mem_scaledQuadResidues, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, mem_quadResidues.mpr
    (Subsingleton.elim (0 : ZMod (p ^ (s - s))) 1 ▸ isQuadResidue_one _), primePowScale_zero p s s⟩⟩
  rintro ⟨x, -, rfl⟩; rw [Subsingleton.elim x 0, primePowScale_zero]

/-- At top valuation level $i = s$, $N_{p, s}^{(s)} = \emptyset$. -/
@[simp, grind =]
theorem scaledQuadNonresidues_self (p : ℕ) [NeZero p] (s : ℕ) :
    scaledQuadNonresidues p s s = ∅ := by
  have := subsingleton_zmod_pow_sub_self p s
  ext z; rw [mem_scaledQuadNonresidues]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  exact fun x hx _ ↦ (isQuadResidue_one (p ^ (s - s))).not_isQuadNonresidue
    (Subsingleton.elim x 1 ▸ mem_quadNonresidues.mp hx)

end ScaledStrataDefs

section ValuationPartition

/-- For $p \ne 0$ and $0 \le i \le s$, $|U_{p, s}^{(i)}| = \varphi(p^{s - i})$. -/
theorem card_scaledUnits {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    #(scaledUnits p s i) = (p ^ (s - i)).totient := by
  rw [scaledUnits_def, Finset.card_image_of_injective _ (primePowScale_injective hi),
    card_unitFinset]

/-- For $p \ne 0$ and $0 \le i \le s$, $R_{p, s}^{(i)}$ and $N_{p, s}^{(i)}$ are disjoint. -/
theorem disjoint_scaledQuadResidues_scaledQuadNonresidues {p s i : ℕ} [NeZero p] (hi : i ≤ s) :
    Disjoint (scaledQuadResidues p s i) (scaledQuadNonresidues p s i) := by
  refine Finset.disjoint_left.mpr fun z hzR hzN ↦ ?_
  rcases mem_scaledQuadResidues.mp hzR with ⟨x, hxR, rfl⟩
  rcases mem_scaledQuadNonresidues.mp hzN with ⟨y, hyN, heq⟩
  have hxy := primePowScale_injective hi heq
  exact (mem_quadResidues.mp hxR).not_isQuadNonresidue (hxy ▸ mem_quadNonresidues.mp hyN)

/-- For $p \ne 0$ and all $s, i \in \mathbb{N}$,
$R_{p, s}^{(i)} \cup N_{p, s}^{(i)} = U_{p, s}^{(i)}$. -/
theorem scaledQuadResidues_union_scaledQuadNonresidues (p : ℕ) [NeZero p] (s i : ℕ) :
    scaledQuadResidues p s i ∪ scaledQuadNonresidues p s i = scaledUnits p s i := by
  rw [scaledQuadResidues_def, scaledQuadNonresidues_def, scaledUnits_def, ← Finset.image_union,
    quadResidues_union_quadNonresidues]

/-- For an odd prime $p \ne 2$ and $i < s$, $|R_{p, s}^{(i)}| = \varphi(p^{s - i}) / 2$. -/
theorem card_scaledQuadResidues {p s i : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hi : i < s) :
    #(scaledQuadResidues p s i) = (p ^ (s - i)).totient / 2 := by
  rw [scaledQuadResidues_def, Finset.card_image_of_injective _ (primePowScale_injective hi.le),
    card_quadResidues_prime_pow hp2 (by omega)]

/-- For an odd prime $p \ne 2$ and $i < s$, $|N_{p, s}^{(i)}| = \varphi(p^{s - i}) / 2$. -/
theorem card_scaledQuadNonresidues {p s i : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hi : i < s) :
    #(scaledQuadNonresidues p s i) = (p ^ (s - i)).totient / 2 := by
  rw [scaledQuadNonresidues_def, Finset.card_image_of_injective _ (primePowScale_injective hi.le),
    card_quadNonresidues_prime_pow hp2 (by omega)]

private lemma mem_scaledUnits_iff_dvd_and_not_dvd {p s i : ℕ} [Fact p.Prime] (hi : i < s)
    (z : ZMod (p ^ s)) :
    z ∈ scaledUnits p s i ↔ p ^ i ∣ z.val ∧ ¬ p ^ (i + 1) ∣ z.val := by
  have hp : p.Prime := Fact.out
  rw [mem_scaledUnits]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxU, rfl⟩
    rw [val_primePowScale hi.le]
    have hx_ndvd : ¬ p ∣ x.val := by
      have hu := mem_unitFinset.mp hxU
      rwa [← x.natCast_zmod_val, isUnit_natCast_iff_not_dvd_pow hp (by omega)] at hu
    refine ⟨dvd_mul_right (p ^ i) x.val, fun h ↦ hx_ndvd ?_⟩
    rw [pow_succ] at h
    exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp h
  · rintro ⟨⟨k, hk⟩, hndvd⟩
    have hps : p ^ i * p ^ (s - i) = p ^ s := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hk_lt : k < p ^ (s - i) := Nat.lt_of_mul_lt_mul_left (hps.symm ▸ hk ▸ z.val_lt)
    have hk_ndvd : ¬ p ∣ k := fun hpk ↦ hndvd (by rw [hk, pow_succ]; exact mul_dvd_mul_left _ hpk)
    refine ⟨(k : ZMod (p ^ (s - i))), mem_unitFinset.mpr ?_, val_injective _ ?_⟩
    · exact (isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hk_ndvd
    · rw [val_primePowScale hi.le, val_natCast_of_lt hk_lt, hk]

/-- For prime $p$, the scaled unit strata $\{U_{p, s}^{(i)}\}_{i=0}^s$ are pairwise disjoint. -/
theorem pairwiseDisjoint_scaledUnits {p : ℕ} [Fact p.Prime] (s : ℕ) :
    (↑(Finset.range (s + 1)) : Set ℕ).PairwiseDisjoint (scaledUnits p s) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  refine Finset.disjoint_left.mpr fun z hzi hzj ↦ ?_
  have h1 := (mem_scaledUnits_iff_dvd_and_not_dvd (by omega : i < s) z).mp hzi
  rcases Nat.eq_or_lt_of_le (show j ≤ s by omega) with rfl | hj_lt
  · rw [scaledUnits_self, Finset.mem_singleton] at hzj
    exact h1.2 (hzj ▸ by simp)
  · have h2 := (mem_scaledUnits_iff_dvd_and_not_dvd hj_lt z).mp hzj
    exact h1.2 (dvd_trans (pow_dvd_pow p (by omega : i + 1 ≤ j)) h2.1)

/-- For prime $p$, $\mathbb{Z}/p^s\mathbb{Z} = \bigsqcup_{i=0}^s U_{p, s}^{(i)}$. -/
theorem biUnion_range_succ_scaledUnits {p : ℕ} [Fact p.Prime] (s : ℕ) :
    (Finset.range (s + 1)).biUnion (scaledUnits p s) = Finset.univ := by
  have hp : p.Prime := Fact.out
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨s, by omega, by simp⟩
  · have hv0 : z.val ≠ 0 := fun h ↦ hz0 (val_injective _ (h.trans (val_zero (n := p ^ s)).symm))
    have hex : ∃ k, ¬ p ^ k ∣ z.val :=
      ⟨s, fun hps ↦ hv0 (Nat.eq_zero_of_dvd_of_lt hps z.val_lt)⟩
    classical
    let k := Nat.find hex
    have hk_not : ¬ p ^ k ∣ z.val := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 ↦ hk_not (by rw [h0, pow_zero]; exact one_dvd _)
    have hk_le : k ≤ s := Nat.find_min' hex fun hps ↦ hv0 (Nat.eq_zero_of_dvd_of_lt hps z.val_lt)
    have hdvd : p ^ (k - 1) ∣ z.val := Decidable.not_not.mp (Nat.find_min hex (by omega))
    have hndvd : ¬ p ^ (k - 1 + 1) ∣ z.val := by rwa [Nat.sub_add_cancel (by omega)]
    exact ⟨k - 1, by omega,
      (mem_scaledUnits_iff_dvd_and_not_dvd (by omega) z).mpr ⟨hdvd, hndvd⟩⟩

end ValuationPartition

section UnitStrataIntersections

private lemma card_vadd_zmod {m : ℕ} (a : ZMod m) (S : Finset (ZMod m)) :
    #(a +ᵥ S) = #S := by
  rw [Finset.vadd_finset_def]
  exact Finset.card_image_of_injective S fun _ _ h ↦
    add_left_cancel ((vadd_eq_add a _).symm.trans (h.trans (vadd_eq_add a _)))

private lemma vadd_image_addHom {G H : Type*} [AddGroup G] [AddGroup H] [DecidableEq G]
    [DecidableEq H] (f : G →+ H) (x : G) (S : Finset G) :
    f x +ᵥ S.image f = (x +ᵥ S).image f := by
  ext y
  simp only [Finset.vadd_finset_def, Finset.mem_image, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨x + s, ⟨s, hs, rfl⟩, map_add f x s⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨f s, ⟨s, hs, rfl⟩, (map_add f x s).symm⟩

private lemma card_image_vadd_inter {G H : Type*} [AddGroup G] [AddGroup H] [DecidableEq G]
    [DecidableEq H] (f : G →+ H) (hf : Function.Injective f) (x : G) (A B : Finset G) :
    #((f x +ᵥ A.image f) ∩ B.image f) = #((x +ᵥ A) ∩ B) := by
  rw [vadd_image_addHom, ← Finset.image_inter _ _ hf, Finset.card_image_of_injective _ hf]

private lemma card_vadd_unitFinset_inter_unitFinset {q k : ℕ} [Fact q.Prime] (hk : 1 ≤ k)
    {u : ZMod (q ^ k)} (hu : u ∈ unitFinset (q ^ k)) :
    #((u +ᵥ unitFinset (q ^ k)) ∩ unitFinset (q ^ k)) = (q - 2) * q ^ (k - 1) := by
  have hq : q.Prime := Fact.out
  let π : ZMod (q ^ k) →+* ZMod q := ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q)
  have hu0 : π u ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_castHom_prime_pow hq hk]
    exact mem_unitFinset.mp hu
  let S₀ : Finset (ZMod q) := (Finset.univ.erase 0).erase (π u)
  have himg : ((u +ᵥ unitFinset (q ^ k)) ∩ unitFinset (q ^ k)) =
      (S₀ ×ˢ Finset.range (q ^ (k - 1))).image
        (fun z : ZMod q × ℕ ↦ ((z.1.val + q * z.2 : ℕ) : ZMod (q ^ k))) := by
    ext y
    have hmem : y ∈ (u +ᵥ unitFinset (q ^ k)) ∩ unitFinset (q ^ k) ↔ π y ∈ S₀ := by
      simp only [S₀, Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image, vadd_eq_add,
        mem_unitFinset, isUnit_iff_castHom_prime_pow hq hk, isUnit_iff_ne_zero, Finset.mem_erase,
        Finset.mem_univ, and_true]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hx0, rfl⟩, hy0⟩
        exact ⟨fun hpu ↦ hx0 (add_left_cancel ((map_add π u x ▸ hpu).trans
          (add_zero (π u)).symm)), hy0⟩
      · rintro ⟨hpu, hy0⟩
        exact ⟨⟨y - u, by rw [map_sub]; exact sub_ne_zero.mpr hpu, add_sub_cancel u y⟩, hy0⟩
    rw [hmem]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hqk : q * q ^ (k - 1) = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      have hπy : (π y).val = y.val % q := by
        have h1 : π y = (y.val : ZMod q) := by
          dsimp only [π]; conv_lhs => rw [← y.natCast_zmod_val, map_natCast]
        rw [h1, val_natCast]
      exact ⟨π y, y.val / q, ⟨hy, Nat.div_lt_of_lt_mul (hqk.symm ▸ y.val_lt)⟩,
        by rw [hπy, Nat.mod_add_div, natCast_zmod_val]⟩
    · rintro ⟨x, lam, ⟨hx, -⟩, rfl⟩
      have hπ : π ((x.val + q * lam : ℕ) : ZMod (q ^ k)) = x := by
        dsimp only [π]; rw [map_natCast, Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul,
          add_zero, natCast_zmod_val]
      rwa [hπ]
  rw [himg, Finset.card_image_of_injOn ((injOn_prime_pow_add_lift hk).mono fun _ hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_product] at hz ⊢; exact ⟨Finset.mem_univ _, hz.2⟩),
    Finset.card_product, Finset.card_range,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; rfl

private lemma exists_scale_dvd_of_lt {p s i k : ℕ} [Fact p.Prime] (hik : i < k) (hk : k ≤ s)
    (y : ZMod (p ^ (s - k))) :
    ∃ w : ZMod (p ^ (s - i)),
      primePowScale p s i w = primePowScale p s k y ∧ p ∣ w.val := by
  have hi : i < s := lt_of_lt_of_le hik hk
  have hdvd : p ^ i ∣ (primePowScale p s k y).val := by
    rw [val_primePowScale hk]
    exact dvd_trans (pow_dvd_pow p hik.le) (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := (Set.ext_iff.mp (range_primePowScaleAddHom (p := p) hi.le) _).mpr hdvd
  rw [primePowScaleAddHom_apply] at hw
  refine ⟨w, hw, ?_⟩
  have hval := congr_arg ZMod.val hw
  rw [val_primePowScale hi.le, val_primePowScale hk] at hval
  have hpow : p ^ k = p ^ i * (p * p ^ (k - i - 1)) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
  rw [hpow, mul_assoc] at hval
  have hw_eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Fact.out : p.Prime).pos) hval
  exact ⟨p ^ (k - i - 1) * y.val, by rw [hw_eq]; ring⟩

private lemma castHom_eq_zero_of_dvd_val {p k : ℕ} [NeZero p] (hk : k ≠ 0) {w : ZMod (p ^ k)}
    (hw : p ∣ w.val) : ZMod.castHom (dvd_pow_self p hk) (ZMod p) w = 0 := by
  have h1 : ZMod.castHom (dvd_pow_self p hk) (ZMod p) w = (w.val : ZMod p) := by
    conv_lhs => rw [← w.natCast_zmod_val, map_natCast]
  rw [h1, (ZMod.natCast_eq_zero_iff w.val p).mpr hw]

private lemma add_mem_unitFinset_of_dvd {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (u : ZMod (p ^ k)) (hu : u ∈ unitFinset (p ^ k)) (w : ZMod (p ^ k)) (hw : p ∣ w.val) :
    u + w ∈ unitFinset (p ^ k) := by
  have hp : p.Prime := Fact.out
  rw [mem_unitFinset, isUnit_iff_castHom_prime_pow hp hk, map_add,
    castHom_eq_zero_of_dvd_val (by omega) hw, add_zero]
  exact (isUnit_iff_castHom_prime_pow hp hk u).mp (mem_unitFinset.mp hu)

private lemma scaledUnits_subset_vadd_image_of_neg_mem {p s i k : ℕ} [Fact p.Prime]
    (hik : i < k) (hk : k ≤ s) {T₀ : Finset (ZMod (p ^ (s - i)))}
    (hT₀ : ∀ u ∈ T₀, ∀ w : ZMod (p ^ (s - i)), p ∣ w.val → u + w ∈ T₀)
    {x : ZMod (p ^ (s - i))} (hnx : -x ∈ T₀) :
    scaledUnits p s k ⊆ primePowScale p s i x +ᵥ T₀.image (primePowScale p s i) := by
  have hi : i < s := lt_of_lt_of_le hik hk
  intro z hz
  rcases mem_scaledUnits.mp hz with ⟨y, -, rfl⟩
  obtain ⟨w, hw, hw_dvd⟩ := exists_scale_dvd_of_lt hik hk y
  rw [← hw]
  let f := primePowScaleAddHom (p := p) hi.le
  change f w ∈ f x +ᵥ T₀.image f
  rw [vadd_image_addHom]
  refine Finset.mem_image_of_mem f ?_
  rw [Finset.vadd_finset_def, Finset.mem_image]
  exact ⟨-x + w, hT₀ (-x) hnx w hw_dvd, by rw [vadd_eq_add]; abel⟩

/-- Equal-valuation diagonal intersection: for prime $q$, $j < t$, and $a \in U_{q, t}^{(j)}$,
$|(a + U_{q, t}^{(j)}) \cap U_{q, t}^{(j)}| = (q - 2) q^{t - j - 1}$. -/
theorem card_vadd_scaledUnits_inter_self_of_lt {q t j : ℕ} [Fact q.Prime] (hj : j < t)
    {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    #((a +ᵥ scaledUnits q t j) ∩ scaledUnits q t j) = (q - 2) * q ^ (t - j - 1) := by
  rcases mem_scaledUnits.mp ha with ⟨u, hu, rfl⟩
  rw [scaledUnits_def]
  exact (card_image_vadd_inter (primePowScaleAddHom hj.le)
    (primePowScaleAddHom_injective hj.le) u _ _).trans
    (card_vadd_unitFinset_inter_unitFinset (by omega) hu)

/-- Equal-valuation higher-stratum intersection: for prime $q$, $j < m \le t$, and
$a \in U_{q, t}^{(j)}$, $|(a + U_{q, t}^{(j)}) \cap U_{q, t}^{(m)}| = \varphi(q^{t - m})$. -/
theorem card_vadd_scaledUnits_inter_of_self_lt {q t j m : ℕ} [Fact q.Prime] (hjm : j < m)
    (hm : m ≤ t) {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    #((a +ᵥ scaledUnits q t j) ∩ scaledUnits q t m) = (q ^ (t - m)).totient := by
  rcases mem_scaledUnits.mp ha with ⟨u, hu, rfl⟩
  have hsub := scaledUnits_subset_vadd_image_of_neg_mem hjm hm
    (add_mem_unitFinset_of_dvd (by omega)) (mem_unitFinset.mpr (mem_unitFinset.mp hu).neg)
  rw [← scaledUnits_def] at hsub
  rw [Finset.inter_eq_right.mpr hsub, card_scaledUnits hm]

/-- Equal-valuation lower-stratum intersection: for prime $q$, $m < j \le t$, and
$a \in U_{q, t}^{(j)}$, $|(a + U_{q, t}^{(j)}) \cap U_{q, t}^{(m)}| = 0$. -/
theorem card_vadd_scaledUnits_inter_of_lt_self {q t j m : ℕ} [Fact q.Prime] (hmj : m < j)
    (hj : j ≤ t) {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    #((a +ᵥ scaledUnits q t j) ∩ scaledUnits q t m) = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_)
  rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
  rcases mem_scaledUnits.mp ha with ⟨u, -, rfl⟩
  let f := primePowScaleAddHom (p := q) hj
  have hz_range : z ∈ Set.range f := by
    change z ∈ f u +ᵥ (unitFinset (q ^ (t - j))).image f at hz1
    rw [vadd_image_addHom, Finset.mem_image] at hz1
    rcases hz1 with ⟨w, -, rfl⟩; exact ⟨w, rfl⟩
  rw [range_primePowScaleAddHom hj, Set.mem_ofPred_eq] at hz_range
  have hzm := (mem_scaledUnits_iff_dvd_and_not_dvd (lt_of_lt_of_le hmj hj) z).mp hz2
  exact hzm.2 (dvd_trans (pow_dvd_pow q (by omega : m + 1 ≤ j)) hz_range)

/-- At the top level $j = t$, $|(a + U_{q, t}^{(t)}) \cap U_{q, t}^{(t)}| = 1$ for
$a \in U_{q, t}^{(t)} = \{0\}$. -/
theorem card_vadd_scaledUnits_self_inter_self {q : ℕ} [NeZero q] (t : ℕ) {a : ZMod (q ^ t)}
    (ha : a ∈ scaledUnits q t t) :
    #((a +ᵥ scaledUnits q t t) ∩ scaledUnits q t t) = 1 := by
  rw [scaledUnits_self] at ha ⊢
  rw [Finset.mem_singleton.mp ha]
  have h0 : (0 : ZMod (q ^ t)) +ᵥ ({0} : Finset (ZMod (q ^ t))) = {0} := by
    ext x; simp [Finset.vadd_finset_def]
  rw [h0, Finset.inter_self, Finset.card_singleton]

/-- Complete equal-valuation trichotomy for $|(a + U_{q, t}^{(j)}) \cap U_{q, t}^{(m)}|$ ($j, m \le
t$, $a \in U_{q, t}^{(j)}$). -/
theorem card_vadd_scaledUnits_inter_eq_ite {q t j m : ℕ} [Fact q.Prime] (hj : j ≤ t) (hm : m ≤ t)
    {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    #((a +ᵥ scaledUnits q t j) ∩ scaledUnits q t m) =
      if m < j then 0
      else if m = j then (if j < t then (q - 2) * q ^ (t - j - 1) else 1)
      else (q ^ (t - m)).totient := by
  split_ifs with hmj hmeq hjt
  · exact card_vadd_scaledUnits_inter_of_lt_self hmj hj ha
  · subst hmeq; exact card_vadd_scaledUnits_inter_self_of_lt hjt ha
  · subst hmeq
    obtain rfl : m = t := by omega
    exact card_vadd_scaledUnits_self_inter_self m ha
  · exact card_vadd_scaledUnits_inter_of_self_lt (by omega) hm ha

private lemma add_mem_of_dvd_higher {p s i : ℕ} [Fact p.Prime] (hi : i < s)
    {S₀ : Finset (ZMod (p ^ (s - i)))}
    (hS₀ : ∀ u ∈ S₀, ∀ w : ZMod (p ^ (s - i)), p ∣ w.val → u + w ∈ S₀)
    {x z : ZMod (p ^ s)} (hx : x ∈ S₀.image (primePowScale p s i))
    (hz : p ^ (i + 1) ∣ z.val) : x + z ∈ S₀.image (primePowScale p s i) := by
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  have hdvd_i : p ^ i ∣ z.val := dvd_trans (pow_dvd_pow p (Nat.le_succ i)) hz
  obtain ⟨w, hw⟩ := (Set.ext_iff.mp (range_primePowScaleAddHom (p := p) hi.le) z).mpr hdvd_i
  rw [primePowScaleAddHom_apply] at hw
  have hw_dvd : p ∣ w.val := by
    rcases hz with ⟨k, hk⟩
    have hval := congr_arg ZMod.val hw
    rw [val_primePowScale hi.le, hk, pow_succ, mul_assoc] at hval
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Fact.out : p.Prime).pos) hval⟩
  rw [← hw, ← primePowScale_add hi.le]
  exact Finset.mem_image_of_mem _ (hS₀ u hu w hw_dvd)

private lemma vadd_subset_image_of_dvd_higher {p s i i' : ℕ} [Fact p.Prime] (hii' : i < i')
    (hi' : i' ≤ s) {S₀ : Finset (ZMod (p ^ (s - i)))}
    (hS₀ : ∀ u ∈ S₀, ∀ w : ZMod (p ^ (s - i)), p ∣ w.val → u + w ∈ S₀)
    {x : ZMod (p ^ s)} (hx : x ∈ S₀.image (primePowScale p s i))
    {S' : Finset (ZMod (p ^ s))} (hS' : ∀ z ∈ S', p ^ i' ∣ z.val) :
    x +ᵥ S' ⊆ S₀.image (primePowScale p s i) := fun _ hy ↦ by
  rw [Finset.vadd_finset_def, Finset.mem_image] at hy
  rcases hy with ⟨z, hz, rfl⟩
  rw [vadd_eq_add]
  exact add_mem_of_dvd_higher (lt_of_lt_of_le hii' hi') hS₀ hx
    (dvd_trans (pow_dvd_pow p (by omega : i + 1 ≤ i')) (hS' z hz))

private lemma vadd_image_eq_self_of_dvd {p s i i' : ℕ} [Fact p.Prime] (hi'i : i' < i)
    (hi : i ≤ s) {S₀ : Finset (ZMod (p ^ (s - i')))}
    (hS₀ : ∀ u ∈ S₀, ∀ w : ZMod (p ^ (s - i')), p ∣ w.val → u + w ∈ S₀)
    {a : ZMod (p ^ s)} (ha : p ^ i ∣ a.val) :
    a +ᵥ S₀.image (primePowScale p s i') = S₀.image (primePowScale p s i') := by
  refine Finset.eq_of_subset_of_card_le (fun _ hy ↦ ?_) (by rw [card_vadd_zmod])
  rw [Finset.vadd_finset_def, Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [vadd_eq_add, add_comm]
  exact add_mem_of_dvd_higher (lt_of_lt_of_le hi'i hi) hS₀ hx
    (dvd_trans (pow_dvd_pow p (by omega : i' + 1 ≤ i)) ha)

/-- Higher-valuation absorption: for prime $q$, $j < j' \le t$, and $a \in U_{q, t}^{(j)}$,
$a + U_{q, t}^{(j')} \subseteq U_{q, t}^{(j)}$. -/
theorem vadd_scaledUnits_subset_of_lt {q t j j' : ℕ} [Fact q.Prime] (hjj' : j < j')
    (hj' : j' ≤ t) {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    a +ᵥ scaledUnits q t j' ⊆ scaledUnits q t j :=
  vadd_subset_image_of_dvd_higher hjj' hj' (add_mem_unitFinset_of_dvd (by omega)) ha
    fun _ hz ↦ by
      rcases mem_scaledUnits.mp hz with ⟨w, -, rfl⟩; rw [val_primePowScale hj']
      exact dvd_mul_right _ _

private lemma disjoint_scaledUnits_of_ne {q t a b : ℕ} [Fact q.Prime] (ha : a ≤ t) (hb : b ≤ t)
    (hab : a ≠ b) : Disjoint (scaledUnits q t a) (scaledUnits q t b) :=
  pairwiseDisjoint_scaledUnits t (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hab

/-- Higher-valuation intersection cardinality: for prime $q$, $j < j' \le t$, $m \le t$, and
$a \in U_{q, t}^{(j)}$, $|(a + U_{q, t}^{(j')}) \cap U_{q, t}^{(m)}|$ equals
$\varphi(q^{t - j'})$ if $m = j$ and $0$ otherwise. -/
theorem card_vadd_scaledUnits_inter_of_lt {q t j j' m : ℕ} [Fact q.Prime] (hjj' : j < j')
    (hj' : j' ≤ t) (hm : m ≤ t) {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    #((a +ᵥ scaledUnits q t j') ∩ scaledUnits q t m) =
      if m = j then (q ^ (t - j')).totient else 0 := by
  have hsub := vadd_scaledUnits_subset_of_lt hjj' hj' ha
  split_ifs with hmj
  · subst hmj
    rw [Finset.inter_eq_left.mpr hsub, card_vadd_zmod, card_scaledUnits hj']
  · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
      ((disjoint_scaledUnits_of_ne (by omega) hm (Ne.symm hmj)).mono_left hsub))

/-- Lower-valuation translation invariance: for prime $q$, $j' < j \le t$, and
$a \in U_{q, t}^{(j)}$, $a + U_{q, t}^{(j')} = U_{q, t}^{(j')}$. -/
theorem vadd_scaledUnits_eq_self_of_gt {q t j j' : ℕ} [Fact q.Prime] (hj'j : j' < j)
    (hj : j ≤ t) {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    a +ᵥ scaledUnits q t j' = scaledUnits q t j' := by
  rcases mem_scaledUnits.mp ha with ⟨u, -, rfl⟩
  exact vadd_image_eq_self_of_dvd hj'j hj (add_mem_unitFinset_of_dvd (by omega))
    (by rw [val_primePowScale hj]; exact dvd_mul_right _ _)

/-- Lower-valuation intersection cardinality: for prime $q$, $j' < j \le t$, $m \le t$, and
$a \in U_{q, t}^{(j)}$, $|(a + U_{q, t}^{(j')}) \cap U_{q, t}^{(m)}|$ equals
$\varphi(q^{t - j'})$ if $m = j'$ and $0$ otherwise. -/
theorem card_vadd_scaledUnits_inter_of_gt {q t j j' m : ℕ} [Fact q.Prime] (hj'j : j' < j)
    (hj : j ≤ t) (hm : m ≤ t) {a : ZMod (q ^ t)} (ha : a ∈ scaledUnits q t j) :
    #((a +ᵥ scaledUnits q t j') ∩ scaledUnits q t m) =
      if m = j' then (q ^ (t - j')).totient else 0 := by
  rw [vadd_scaledUnits_eq_self_of_gt hj'j hj ha]
  split_ifs with hmj'
  · subst hmj'; rw [Finset.inter_self, card_scaledUnits (by omega)]
  · exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
      (disjoint_scaledUnits_of_ne (by omega) hm (Ne.symm hmj')))

end UnitStrataIntersections

section QuadraticStrataIntersections

private lemma card_vadd_scaled_inter_eq {p s i : ℕ} [NeZero p] (hi : i ≤ s)
    (A B : Finset (ZMod (p ^ (s - i)))) (x : ZMod (p ^ (s - i))) :
    #((primePowScale p s i x +ᵥ A.image (primePowScale p s i)) ∩
        B.image (primePowScale p s i)) = #((x +ᵥ A) ∩ B) :=
  card_image_vadd_inter (primePowScaleAddHom hi) (primePowScaleAddHom_injective hi) x A B

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + R_{p, s}^{(i)}) \cap R_{p, s}^{(i)}| = \frac{p - 3}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledQuadResidues {p s i : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hi : i < s) {r : ZMod (p ^ s)} (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadResidues p s i) ∩ scaledQuadResidues p s i) =
      (p - 3) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadResidues.mp hr with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadResidues_inter_quadResidues_prime_pow hp4 (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + N_{p, s}^{(i)}) \cap R_{p, s}^{(i)}| = \frac{p - 3}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledQuadResidues {p s i : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hi : i < s) {r : ZMod (p ^ s)} (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadNonresidues p s i) ∩ scaledQuadResidues p s i) =
      (p - 3) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadResidues.mp hr with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadNonresidues_inter_quadResidues_prime_pow hp4 (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + N_{p, s}^{(i)}) \cap N_{p, s}^{(i)}| = \frac{p - 3}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledQuadNonresidues {p s i : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hi : i < s) {r : ZMod (p ^ s)} (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadNonresidues p s i) ∩ scaledQuadNonresidues p s i) =
      (p - 3) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadResidues.mp hr with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadNonresidues_inter_quadNonresidues_prime_pow hp4 (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + R_{p, s}^{(i)}) \cap N_{p, s}^{(i)}| = \frac{p + 1}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledQuadNonresidues {p s i : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hi : i < s) {r : ZMod (p ^ s)} (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadResidues p s i) ∩ scaledQuadNonresidues p s i) =
      (p + 1) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadResidues.mp hr with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadResidues_inter_quadNonresidues_prime_pow hp4 (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + N_{p, s}^{(i)}) \cap N_{p, s}^{(i)}| = \frac{p - 3}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledQuadNonresidues_of_mem_nonres {p s i : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hi : i < s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadNonresidues p s i) ∩ scaledQuadNonresidues p s i) =
      (p - 3) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadNonresidues.mp hn with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadNonresidues_inter_quadNonresidues_of_mem_quadNonresidues_prime_pow hp4
      (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + R_{p, s}^{(i)}) \cap R_{p, s}^{(i)}| = \frac{p - 3}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledQuadResidues_of_mem_nonres {p s i : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hi : i < s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadResidues p s i) ∩ scaledQuadResidues p s i) =
      (p - 3) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadNonresidues.mp hn with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadResidues_inter_quadResidues_of_mem_quadNonresidues_prime_pow hp4 (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + R_{p, s}^{(i)}) \cap N_{p, s}^{(i)}| = \frac{p - 3}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledQuadNonresidues_of_mem_nonres {p s i : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hi : i < s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadResidues p s i) ∩ scaledQuadNonresidues p s i) =
      (p - 3) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadNonresidues.mp hn with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadResidues_inter_quadNonresidues_of_mem_quadNonresidues_prime_pow hp4
      (by omega) hx)

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + N_{p, s}^{(i)}) \cap R_{p, s}^{(i)}| = \frac{p + 1}{4} p^{s - i - 1}$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledQuadResidues_of_mem_nonres {p s i : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hi : i < s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadNonresidues p s i) ∩ scaledQuadResidues p s i) =
      (p + 1) / 4 * p ^ (s - i - 1) := by
  rcases mem_scaledQuadNonresidues.mp hn with ⟨x, hx, rfl⟩
  exact (card_vadd_scaled_inter_eq hi.le _ _ x).trans
    (card_vadd_quadNonresidues_inter_quadResidues_of_mem_quadNonresidues_prime_pow hp4
      (by omega) hx)

private lemma add_mem_quadResidues_of_dvd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (u : ZMod (p ^ k)) (hu : u ∈ quadResidues (p ^ k)) (w : ZMod (p ^ k)) (hw : p ∣ w.val) :
    u + w ∈ quadResidues (p ^ k) := by
  rw [mem_quadResidues_iff_castHom_prime_pow hp2 hk, map_add,
    castHom_eq_zero_of_dvd_val (by omega) hw, add_zero]
  exact (mem_quadResidues_iff_castHom_prime_pow hp2 hk u).mp hu

private lemma add_mem_quadNonresidues_of_dvd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (u : ZMod (p ^ k)) (hu : u ∈ quadNonresidues (p ^ k)) (w : ZMod (p ^ k)) (hw : p ∣ w.val) :
    u + w ∈ quadNonresidues (p ^ k) := by
  rw [mem_quadNonresidues_iff_castHom_prime_pow hp2 hk, map_add,
    castHom_eq_zero_of_dvd_val (by omega) hw, add_zero]
  exact (mem_quadNonresidues_iff_castHom_prime_pow hp2 hk u).mp hu

private lemma castHom_add_ne_zero_of_same {p s i k : ℕ} [Fact p.Prime] (hik : i < k) (hk : k ≤ s)
    {x y : ZMod (p ^ (s - i))} {z : ZMod (p ^ s)}
    (heq : primePowScale p s i x + primePowScale p s i y = z) (hzk : z ∈ scaledUnits p s k) :
    ZMod.castHom (dvd_pow_self p (by omega : s - i ≠ 0)) (ZMod p) y =
      -ZMod.castHom (dvd_pow_self p (by omega : s - i ≠ 0)) (ZMod p) x := by
  have hi : i < s := lt_of_lt_of_le hik hk
  rcases mem_scaledUnits.mp hzk with ⟨w, -, rfl⟩
  obtain ⟨w', hw', hp_dvd⟩ := exists_scale_dvd_of_lt hik hk w
  rw [← primePowScale_add hi.le, ← hw'] at heq
  have hxy : x + y = w' := primePowScale_injective hi.le heq
  have hπ0 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x + y) = 0 := by
    rw [hxy]; exact castHom_eq_zero_of_dvd_val (by omega) hp_dvd
  rw [map_add] at hπ0
  linear_combination hπ0

private lemma disjoint_vadd_image_scaledUnits_of_lt {p s i k : ℕ} [Fact p.Prime] (hik : i < k)
    (hk : k ≤ s) {S₀ : Finset (ZMod (p ^ (s - i)))}
    (hneg : ∀ x ∈ S₀, -ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x ∉
      S₀.image (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)))
    {a : ZMod (p ^ s)} (ha : a ∈ S₀.image (primePowScale p s i)) :
    Disjoint (a +ᵥ S₀.image (primePowScale p s i)) (scaledUnits p s k) := by
  refine Finset.disjoint_left.mpr fun z hza hzk ↦ ?_
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rw [Finset.vadd_finset_def, Finset.mem_image] at hza
  rcases hza with ⟨y', hy', heq⟩
  rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
  rw [vadd_eq_add] at heq
  have hπy := castHom_add_ne_zero_of_same hik hk heq hzk
  exact hneg x hx (hπy ▸ Finset.mem_image_of_mem _ hy)

/-- For prime $p \equiv 3 \pmod 4$, $i < k \le s$, and $r \in R_{p, s}^{(i)}$,
$r + R_{p, s}^{(i)}$ is disjoint from $U_{p, s}^{(k)}$. -/
theorem disjoint_vadd_scaledQuadResidues_scaledUnits_of_lt {p s i k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hik : i < k) (hk : k ≤ s) {r : ZMod (p ^ s)}
    (hr : r ∈ scaledQuadResidues p s i) :
    Disjoint (r +ᵥ scaledQuadResidues p s i) (scaledUnits p s k) := by
  have hp2 : p ≠ 2 := by omega
  refine disjoint_vadd_image_scaledUnits_of_lt hik hk (fun x hx hmem ↦ ?_) hr
  rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
  have hxR := mem_quadResidues.mp ((mem_quadResidues_iff_castHom_prime_pow hp2 (by omega) x).mp hx)
  have hyR := mem_quadResidues.mp ((mem_quadResidues_iff_castHom_prime_pow hp2 (by omega) y).mp hy)
  exact hyR.not_isQuadNonresidue (hy_eq ▸ (isQuadNonresidue_neg_iff_isQuadResidue hp4 _).mpr hxR)

/-- For prime $p \equiv 3 \pmod 4$, $i < k \le s$, and $n \in N_{p, s}^{(i)}$,
$n + N_{p, s}^{(i)}$ is disjoint from $U_{p, s}^{(k)}$. -/
theorem disjoint_vadd_scaledQuadNonresidues_scaledUnits_of_lt {p s i k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hik : i < k) (hk : k ≤ s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    Disjoint (n +ᵥ scaledQuadNonresidues p s i) (scaledUnits p s k) := by
  have hp2 : p ≠ 2 := by omega
  refine disjoint_vadd_image_scaledUnits_of_lt hik hk (fun x hx hmem ↦ ?_) hn
  rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
  have hxN := mem_quadNonresidues.mp
    ((mem_quadNonresidues_iff_castHom_prime_pow hp2 (by omega) x).mp hx)
  have hyN := mem_quadNonresidues.mp
    ((mem_quadNonresidues_iff_castHom_prime_pow hp2 (by omega) y).mp hy)
  exact ((isQuadResidue_neg_iff_isQuadNonresidue hp4 _).mpr hxN).not_isQuadNonresidue (hy_eq ▸ hyN)

/-- For prime $p \equiv 3 \pmod 4$, $i < k \le s$, and $r \in R_{p, s}^{(i)}$,
$U_{p, s}^{(k)} \subseteq r + N_{p, s}^{(i)}$. -/
theorem scaledUnits_subset_vadd_scaledQuadNonresidues_of_lt {p s i k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hik : i < k) (hk : k ≤ s) {r : ZMod (p ^ s)}
    (hr : r ∈ scaledQuadResidues p s i) :
    scaledUnits p s k ⊆ r +ᵥ scaledQuadNonresidues p s i := by
  rcases mem_scaledQuadResidues.mp hr with ⟨x, hx, rfl⟩
  refine scaledUnits_subset_vadd_image_of_neg_mem hik hk
    (add_mem_quadNonresidues_of_dvd (by omega) (by omega)) ?_
  rw [mem_quadNonresidues, ← isQuadResidue_neg_iff_isQuadNonresidue_prime_pow hp4 (by omega),
    neg_neg]
  exact mem_quadResidues.mp hx

/-- For prime $p \equiv 3 \pmod 4$, $i < k \le s$, and $n \in N_{p, s}^{(i)}$,
$U_{p, s}^{(k)} \subseteq n + R_{p, s}^{(i)}$. -/
theorem scaledUnits_subset_vadd_scaledQuadResidues_of_lt {p s i k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hik : i < k) (hk : k ≤ s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    scaledUnits p s k ⊆ n +ᵥ scaledQuadResidues p s i := by
  rcases mem_scaledQuadNonresidues.mp hn with ⟨x, hx, rfl⟩
  refine scaledUnits_subset_vadd_image_of_neg_mem hik hk
    (add_mem_quadResidues_of_dvd (by omega) (by omega)) ?_
  rw [mem_quadResidues, isQuadResidue_neg_iff_isQuadNonresidue_prime_pow hp4 (by omega)]
  exact mem_quadNonresidues.mp hx

/-- For prime $p \equiv 3 \pmod 4$, $i < k < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + N_{p, s}^{(i)}) \cap R_{p, s}^{(k)}| = \varphi(p^{s - k}) / 2$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledQuadResidues_of_lt {p s i k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hik : i < k) (hk : k < s) {r : ZMod (p ^ s)}
    (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadNonresidues p s i) ∩ scaledQuadResidues p s k) =
      (p ^ (s - k)).totient / 2 := by
  rw [Finset.inter_eq_right.mpr (Finset.subset_union_left.trans
      (scaledQuadResidues_union_scaledQuadNonresidues p s k ▸
        scaledUnits_subset_vadd_scaledQuadNonresidues_of_lt hp4 hik hk.le hr)),
    card_scaledQuadResidues (by omega) hk]

/-- For prime $p \equiv 3 \pmod 4$, $i < k < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + N_{p, s}^{(i)}) \cap N_{p, s}^{(k)}| = \varphi(p^{s - k}) / 2$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledQuadNonresidues_of_lt {p s i k : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hik : i < k) (hk : k < s) {r : ZMod (p ^ s)}
    (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadNonresidues p s i) ∩ scaledQuadNonresidues p s k) =
      (p ^ (s - k)).totient / 2 := by
  rw [Finset.inter_eq_right.mpr (Finset.subset_union_right.trans
      (scaledQuadResidues_union_scaledQuadNonresidues p s k ▸
        scaledUnits_subset_vadd_scaledQuadNonresidues_of_lt hp4 hik hk.le hr)),
    card_scaledQuadNonresidues (by omega) hk]

/-- For prime $p \equiv 3 \pmod 4$, $i < k < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + R_{p, s}^{(i)}) \cap R_{p, s}^{(k)}| = \varphi(p^{s - k}) / 2$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledQuadResidues_of_lt {p s i k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hik : i < k) (hk : k < s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadResidues p s i) ∩ scaledQuadResidues p s k) =
      (p ^ (s - k)).totient / 2 := by
  rw [Finset.inter_eq_right.mpr (Finset.subset_union_left.trans
      (scaledQuadResidues_union_scaledQuadNonresidues p s k ▸
        scaledUnits_subset_vadd_scaledQuadResidues_of_lt hp4 hik hk.le hn)),
    card_scaledQuadResidues (by omega) hk]

/-- For prime $p \equiv 3 \pmod 4$, $i < k < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + R_{p, s}^{(i)}) \cap N_{p, s}^{(k)}| = \varphi(p^{s - k}) / 2$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledQuadNonresidues_of_lt {p s i k : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hik : i < k) (hk : k < s) {n : ZMod (p ^ s)}
    (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadResidues p s i) ∩ scaledQuadNonresidues p s k) =
      (p ^ (s - k)).totient / 2 := by
  rw [Finset.inter_eq_right.mpr (Finset.subset_union_right.trans
      (scaledQuadResidues_union_scaledQuadNonresidues p s k ▸
        scaledUnits_subset_vadd_scaledQuadResidues_of_lt hp4 hik hk.le hn)),
    card_scaledQuadNonresidues (by omega) hk]

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $r \in R_{p, s}^{(i)}$,
$|(r + N_{p, s}^{(i)}) \cap U_{p, s}^{(s)}| = 1$. -/
theorem card_vadd_scaledQuadNonresidues_inter_scaledUnits_self {p s i : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hi : i < s) {r : ZMod (p ^ s)} (hr : r ∈ scaledQuadResidues p s i) :
    #((r +ᵥ scaledQuadNonresidues p s i) ∩ scaledUnits p s s) = 1 := by
  rw [Finset.inter_eq_right.mpr
      (scaledUnits_subset_vadd_scaledQuadNonresidues_of_lt hp4 hi le_rfl hr),
    scaledUnits_self, Finset.card_singleton]

/-- For prime $p \equiv 3 \pmod 4$, $i < s$, and $n \in N_{p, s}^{(i)}$,
$|(n + R_{p, s}^{(i)}) \cap U_{p, s}^{(s)}| = 1$. -/
theorem card_vadd_scaledQuadResidues_inter_scaledUnits_self {p s i : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hi : i < s) {n : ZMod (p ^ s)} (hn : n ∈ scaledQuadNonresidues p s i) :
    #((n +ᵥ scaledQuadResidues p s i) ∩ scaledUnits p s s) = 1 := by
  rw [Finset.inter_eq_right.mpr
      (scaledUnits_subset_vadd_scaledQuadResidues_of_lt hp4 hi le_rfl hn),
    scaledUnits_self, Finset.card_singleton]

/-- Higher-valuation perturbation into $R_{p, s}^{(i)}$: for an odd prime $p \ne 2$, $i < i' \le s$,
$r \in R_{p, s}^{(i)}$, and $S' \subseteq \{z : p^{i'} \mid \widetilde{z}\}$,
$r + S' \subseteq R_{p, s}^{(i)}$. -/
theorem vadd_subset_scaledQuadResidues_of_lt {p s i i' : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hii' : i < i') (hi' : i' ≤ s) {r : ZMod (p ^ s)} (hr : r ∈ scaledQuadResidues p s i)
    {S' : Finset (ZMod (p ^ s))} (hS' : ∀ z ∈ S', p ^ i' ∣ z.val) :
    r +ᵥ S' ⊆ scaledQuadResidues p s i :=
  vadd_subset_image_of_dvd_higher hii' hi'
    (add_mem_quadResidues_of_dvd hp2 (by omega)) hr hS'

/-- Higher-valuation perturbation into $N_{p, s}^{(i)}$: for an odd prime $p \ne 2$, $i < i' \le s$,
$n \in N_{p, s}^{(i)}$, and $S' \subseteq \{z : p^{i'} \mid \widetilde{z}\}$,
$n + S' \subseteq N_{p, s}^{(i)}$. -/
theorem vadd_subset_scaledQuadNonresidues_of_lt {p s i i' : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hii' : i < i') (hi' : i' ≤ s) {n : ZMod (p ^ s)} (hn : n ∈ scaledQuadNonresidues p s i)
    {S' : Finset (ZMod (p ^ s))} (hS' : ∀ z ∈ S', p ^ i' ∣ z.val) :
    n +ᵥ S' ⊆ scaledQuadNonresidues p s i :=
  vadd_subset_image_of_dvd_higher hii' hi'
    (add_mem_quadNonresidues_of_dvd hp2 (by omega)) hn hS'

/-- Lower-valuation invariance of $R_{p, s}^{(i')}$: for an odd prime $p \ne 2$, $i' < i \le s$,
and $a \in \mathbb{Z}/p^s\mathbb{Z}$ with $p^i \mid \widetilde{a}$,
$a + R_{p, s}^{(i')} = R_{p, s}^{(i')}$. -/
theorem vadd_scaledQuadResidues_eq_self_of_dvd {p s i i' : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hi'i : i' < i) (hi : i ≤ s) {a : ZMod (p ^ s)} (ha : p ^ i ∣ a.val) :
    a +ᵥ scaledQuadResidues p s i' = scaledQuadResidues p s i' :=
  vadd_image_eq_self_of_dvd hi'i hi (add_mem_quadResidues_of_dvd hp2 (by omega)) ha

/-- Lower-valuation invariance of $N_{p, s}^{(i')}$: for an odd prime $p \ne 2$, $i' < i \le s$,
and $a \in \mathbb{Z}/p^s\mathbb{Z}$ with $p^i \mid \widetilde{a}$,
$a + N_{p, s}^{(i')} = N_{p, s}^{(i')}$. -/
theorem vadd_scaledQuadNonresidues_eq_self_of_dvd {p s i i' : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hi'i : i' < i) (hi : i ≤ s) {a : ZMod (p ^ s)} (ha : p ^ i ∣ a.val) :
    a +ᵥ scaledQuadNonresidues p s i' = scaledQuadNonresidues p s i' :=
  vadd_image_eq_self_of_dvd hi'i hi (add_mem_quadNonresidues_of_dvd hp2 (by omega)) ha

end QuadraticStrataIntersections

section CRTAddEquivAndIntersections

/-- For coprime nonzero moduli $m_1, m_2$, the Chinese Remainder map
$\Psi_{m_1, m_2}(x, y) = m_2 \widetilde{x} + m_1 \widetilde{y} \bmod (m_1 m_2)$ packaged as an
additive group isomorphism $(\mathbb{Z}/m_1\mathbb{Z}) \times (\mathbb{Z}/m_2\mathbb{Z}) \simeq+
\mathbb{Z}/(m_1 m_2)\mathbb{Z}$. -/
def crtAddEquiv {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    ZMod m₁ × ZMod m₂ ≃+ ZMod (m₁ * m₂) where
  toFun := crtAddMap m₁ m₂
  invFun z :=
    ((m₂ : ZMod m₁)⁻¹ * (ZMod.chineseRemainder hcop z).1,
     (m₁ : ZMod m₂)⁻¹ * (ZMod.chineseRemainder hcop z).2)
  left_inv := fun ⟨x, y⟩ ↦ by
    dsimp only; rw [chineseRemainder_crtAddMap]; ext <;> dsimp only
    · rw [← mul_assoc, inv_mul_of_unit _ ((isUnit_iff_coprime m₂ m₁).mpr hcop.symm), one_mul]
    · rw [← mul_assoc, inv_mul_of_unit _ ((isUnit_iff_coprime m₁ m₂).mpr hcop), one_mul]
  right_inv z := (ZMod.chineseRemainder hcop).injective <| by
    dsimp only; rw [chineseRemainder_crtAddMap]; ext <;> dsimp only
    · rw [← mul_assoc, mul_inv_of_unit _ ((isUnit_iff_coprime m₂ m₁).mpr hcop.symm), one_mul]
    · rw [← mul_assoc, mul_inv_of_unit _ ((isUnit_iff_coprime m₁ m₂).mpr hcop), one_mul]
  map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_add, chineseRemainder_crtAddMap, chineseRemainder_crtAddMap,
      chineseRemainder_crtAddMap]
    ext <;> simp [mul_add]

/-- Forward evaluation of `ZMod.crtAddEquiv` agrees with `ZMod.crtAddMap`. -/
@[simp, grind =]
theorem crtAddEquiv_apply {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂)
    (xy : ZMod m₁ × ZMod m₂) :
    crtAddEquiv hcop xy = crtAddMap m₁ m₂ xy := by rfl

/-- Explicit inverse formula for `ZMod.crtAddEquiv` via `ZMod.chineseRemainder`. -/
@[simp, grind =]
theorem crtAddEquiv_symm_apply {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂)
    (z : ZMod (m₁ * m₂)) :
    (crtAddEquiv hcop).symm z =
      ((m₂ : ZMod m₁)⁻¹ * (ZMod.chineseRemainder hcop z).1,
       (m₁ : ZMod m₂)⁻¹ * (ZMod.chineseRemainder hcop z).2) := by rfl

/-- **Chinese Remainder Theorem Cartesian translation-intersection factorization**: for coprime
nonzero moduli $m_1, m_2$, finite subsets $S_1, T_1 \subseteq \mathbb{Z}/m_1\mathbb{Z}$ and
$S_2, T_2 \subseteq \mathbb{Z}/m_2\mathbb{Z}$, and $(a_1, a_2) \in (\mathbb{Z}/m_1\mathbb{Z})
\times (\mathbb{Z}/m_2\mathbb{Z})$,
$|\bigl(\Psi(a_1, a_2) + \Psi(S_1 \times S_2)\bigr) \cap \Psi(T_1 \times T_2)| =
|(a_1 + S_1) \cap T_1| \cdot |(a_2 + S_2) \cap T_2|$. -/
theorem card_vadd_image_crtAddEquiv_inter {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) (S₁ T₁ : Finset (ZMod m₁)) (S₂ T₂ : Finset (ZMod m₂))
    (a₁ : ZMod m₁) (a₂ : ZMod m₂) :
    #(((crtAddEquiv hcop (a₁, a₂)) +ᵥ (S₁ ×ˢ S₂).image (crtAddEquiv hcop)) ∩
        (T₁ ×ˢ T₂).image (crtAddEquiv hcop)) =
      #((a₁ +ᵥ S₁) ∩ T₁) * #((a₂ +ᵥ S₂) ∩ T₂) := by
  let f := (crtAddEquiv hcop).toAddMonoidHom
  change #((f (a₁, a₂) +ᵥ (S₁ ×ˢ S₂).image f) ∩ (T₁ ×ˢ T₂).image f) = _
  rw [card_image_vadd_inter f (crtAddEquiv hcop).injective]
  suffices ((a₁, a₂) +ᵥ (S₁ ×ˢ S₂)) ∩ (T₁ ×ˢ T₂) = ((a₁ +ᵥ S₁) ∩ T₁) ×ˢ ((a₂ +ᵥ S₂) ∩ T₂) by
    rw [this, Finset.card_product]
  ext ⟨x, y⟩
  simp only [Finset.mem_inter, Finset.mem_product, Finset.vadd_finset_def, Finset.mem_image,
    Prod.exists, vadd_eq_add, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩, hxT, hyT⟩; exact ⟨⟨⟨u, hu, rfl⟩, hxT⟩, ⟨⟨v, hv, rfl⟩, hyT⟩⟩
  · rintro ⟨⟨⟨u, hu, rfl⟩, hxT⟩, ⟨⟨v, hv, rfl⟩, hyT⟩⟩; exact ⟨⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩, hxT, hyT⟩

/-- Concrete valuation-partition witness in $\mathbb{Z}/9\mathbb{Z}$ ($p = 3$, $s = 2$):
$|U_{3, 2}^{(0)}| = 6$, $|U_{3, 2}^{(1)}| = 2$, and $|U_{3, 2}^{(2)}| = 1$. -/
theorem scaledUnits_three_two_witness :
    #(scaledUnits 3 2 0) = 6 ∧ #(scaledUnits 3 2 1) = 2 ∧ #(scaledUnits 3 2 2) = 1 :=
  ⟨by rw [card_scaledUnits (by decide)]; decide,
   by rw [card_scaledUnits (by decide)]; decide,
   by rw [card_scaledUnits (by decide)]; decide⟩

/-- Concrete Chinese Remainder intersection witness in $\mathbb{Z}/15\mathbb{Z}$ ($m_1 = 3$,
$m_2 = 5$): translating $\Psi(U_3 \times U_5) = U_{15}$ by $\Psi(1, 1)$ intersects $U_{15}$ in
$(3 - 2)(5 - 2) = 3$ elements. -/
theorem card_vadd_image_crtAddEquiv_fifteen_witness :
    let hcop : (3 : ℕ).Coprime 5 := by decide
    #(((crtAddEquiv hcop (1, 1)) +ᵥ (unitFinset 3 ×ˢ unitFinset 5).image (crtAddEquiv hcop)) ∩
        (unitFinset 3 ×ˢ unitFinset 5).image (crtAddEquiv hcop)) = 3 := by
  intro hcop
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [card_vadd_image_crtAddEquiv_inter]
  have h3 : #(((1 : ZMod 3) +ᵥ unitFinset 3) ∩ unitFinset 3) = 1 := by
    simpa using card_vadd_scaledUnits_inter_self_of_lt (q := 3) (t := 1) (j := 0) (by decide)
      (by rw [scaledUnits_zero, mem_unitFinset]; exact isUnit_one)
  have h5 : #(((1 : ZMod 5) +ᵥ unitFinset 5) ∩ unitFinset 5) = 3 := by
    simpa using card_vadd_scaledUnits_inter_self_of_lt (q := 5) (t := 1) (j := 0) (by decide)
      (by rw [scaledUnits_zero, mem_unitFinset]; exact isUnit_one)
  rw [h3, h5]

end CRTAddEquivAndIntersections

end ZMod
