module

public import PaperLib.Dynamics.Complex.QuadraticKneading.Conspicuous
public import PaperLib.Dynamics.Circle.Lamination.Defs

/-!
# Characteristic Minor-Leaf Orbits and Pairwise Unlinkedness

Characteristic orbit condition, orbit avoidance equivalence, iterated leaves (minor, major, and
co-major leaves) as unordered distinct pairs in `Symm2 UnitAddCircle`, shortest-leaf length
property, wake-piece endpoint containment, pairwise unlinkedness
(`Order.Circular.IsPairwiseUnlinked`) of the orbit leaf family, and disjointness from
$\mathrm{int}(\Pi_0(a, b))$ and from individual connected components of $\Pi_0(a, b)$.

## Main declarations
- Characteristic condition & orbit avoidance: `PaperLib.Dynamics.IsCharacteristicOrbit`,
  `PaperLib.Dynamics.angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_interior_piZero`,
  `PaperLib.Dynamics.angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_circleIoo`,
  `PaperLib.Dynamics.angleCodingMinus_self_eq_angleCodingPlus_self_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.isCharacteristicOrbit_iff_orbitAvoidance`.
- Iterated leaves & orbit leaf family:
  `PaperLib.Dynamics.iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.orbitChord`, `PaperLib.Dynamics.minorLeaf`,
  `PaperLib.Dynamics.iteratedLeaf`, `PaperLib.Dynamics.majorLeaf`,
  `PaperLib.Dynamics.coMajorLeaf`, `PaperLib.Dynamics.orbitLeafFamily`,
  `PaperLib.Dynamics.mem_orbitLeafFamily_iff`,
  `PaperLib.Dynamics.mem_orbitLeafFamily_iff_iteratedLeaf`,
  `PaperLib.Dynamics.areUnlinked_majorLeaf_coMajorLeaf`.
- Properties of characteristic minor-leaf orbits:
  `PaperLib.Dynamics.mem_closure_wakePiece_of_isCharacteristicOrbit`,
  `PaperLib.Dynamics.endpoints_mem_closure_wakePiece_kneadingWord`,
  `PaperLib.Dynamics.isPairwiseUnlinked_orbitLeafFamily`,
  `PaperLib.Dynamics.dist_minorLeaf_eq_sub`,
  `PaperLib.Dynamics.dist_minorLeaf_le_iterate_of_isCharacteristicOrbit`,
  `PaperLib.Dynamics.dist_minorLeaf_le_coMajorLeaf_of_isCharacteristicOrbit`,
  `PaperLib.Dynamics.dist_minorLeaf_le_of_mem_orbitLeafFamily`,
  `PaperLib.Dynamics.endpoints_notMem_interior_piZero_of_mem_orbitLeafFamily`,
  `PaperLib.Dynamics.not_both_endpoints_mem_piZero_left_of_mem_orbitLeafFamily`,
  `PaperLib.Dynamics.not_both_endpoints_mem_piZero_right_of_mem_orbitLeafFamily`.
- Concrete examples: `PaperLib.Dynamics.isCharacteristicOrbit_basilica`,
  `PaperLib.Dynamics.isCharacteristicOrbit_rabbit`,
  `PaperLib.Dynamics.isCharacteristicOrbit_airplane`.

## References
- W. Thurston, *On the Geometry and Dynamics of Iterated Rational Maps*, in *Complex Dynamics*,
  A K Peters/CRC Press, 2009, pp. 3–130 (DOI: 10.1201/b10617-3).
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006 (ISBN 978-0-691-12488-9).
- D. Schleicher, *Internal Addresses of the Mandelbrot Set and Galois Groups of Polynomials*,
  Arnold Math. J. 3 (2016), no. 1, 1–35 (DOI: 10.1007/s40598-016-0042-x).
-/

public section

namespace PaperLib.Dynamics
open _root_.Dynamics Function Set

/-! ### Characteristic orbit condition and orbit avoidance -/

section CharacteristicOrbit

/-- Characteristic orbit condition for an ordered angle pair $(a, b)$:
$I_a^-(a) = I_a^-(b)$ and $I_b^+(b) = I_b^+(a)$. -/
@[expose] def IsCharacteristicOrbit (a b : ℝ) : Prop :=
  angleCodingMinus a (a : UnitAddCircle) = angleCodingMinus a (b : UnitAddCircle) ∧
    angleCodingPlus b (b : UnitAddCircle) = angleCodingPlus b (a : UnitAddCircle)

lemma isCharacteristicOrbit_def (a b : ℝ) :
    IsCharacteristicOrbit a b =
      (angleCodingMinus a (a : UnitAddCircle) = angleCodingMinus a (b : UnitAddCircle) ∧
        angleCodingPlus b (b : UnitAddCircle) = angleCodingPlus b (a : UnitAddCircle)) := by rfl

@[simp, grind =] lemma isCharacteristicOrbit_iff (a b : ℝ) :
    IsCharacteristicOrbit a b ↔
      angleCodingMinus a (a : UnitAddCircle) = angleCodingMinus a (b : UnitAddCircle) ∧
        angleCodingPlus b (b : UnitAddCircle) = angleCodingPlus b (a : UnitAddCircle) := Iff.rfl

private lemma eq_of_coe_eq_of_abs_sub_lt_one {x y : ℝ} (h1 : -1 < x - y) (h2 : x - y < 1)
    (hxy : (x : UnitAddCircle) = (y : UnitAddCircle)) : x = y := by
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x y).mp hxy
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
  have hk2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hk; linarith

private lemma interior_piZero_eq_preimage_circleIoo {a b : ℝ} (hba : b - a < 1) :
    interior (piZero a b) = circleMulMap 2 ⁻¹' circleIoo a b := by
  rw [← interior_circleIcc_eq_circleIoo hba, ← piOne_def, piZero_def]
  exact Subset.antisymm
    (fun z hz ↦ (interior_maximal (image_subset_iff.mpr interior_subset)
      (isOpenMap_circleMulMap (by omega : 1 ≤ 2) _ isOpen_interior)) ⟨z, hz, rfl⟩)
    (interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_circleMulMap 2)))

private lemma mem_interior_piZero_iff_circleMulMap_mem_circleIoo {a b : ℝ} (hba : b - a < 1)
    (θ : UnitAddCircle) : θ ∈ interior (piZero a b) ↔ circleMulMap 2 θ ∈ circleIoo a b := by
  rw [interior_piZero_eq_preimage_circleIoo hba]; rfl

/-- For $a < b$ with $b - a < 1$, $I_a^-(x) = I_b^+(x)$ holds iff the forward orbit of $x$ avoids
$\mathrm{int}(\Pi_0(a, b))$. -/
theorem angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_interior_piZero {a b : ℝ}
    (hab : a < b) (hba : b - a < 1) (x : UnitAddCircle) :
    angleCodingMinus a x = angleCodingPlus b x ↔
      ∀ k : ℕ, (circleMulMap 2)^[k] x ∉ interior (piZero a b) := by
  simp only [funext_iff, angleCodingMinus_apply, angleCodingPlus_apply,
    minusStep_eq_plusStep_iff_notMem_interior_piZero hab hba]

/-- For $a < b$ with $b - a < 1$, $I_a^-(x) = I_b^+(x)$ holds iff every positive iterate
$\sigma^m(x)$ ($m \ge 1$) avoids the open arc $(a, b)_{\mathbb{S}}$. -/
theorem angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_circleIoo {a b : ℝ}
    (hab : a < b) (hba : b - a < 1) (x : UnitAddCircle) :
    angleCodingMinus a x = angleCodingPlus b x ↔
      ∀ m : ℕ, 1 ≤ m → (circleMulMap 2)^[m] x ∉ circleIoo a b := by
  rw [angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_interior_piZero hab hba]
  refine ⟨fun h m hm ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (m - 1)
    rwa [mem_interior_piZero_iff_circleMulMap_mem_circleIoo hba,
      ← Function.iterate_succ_apply' (circleMulMap 2), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm] at hk
  · rw [mem_interior_piZero_iff_circleMulMap_mem_circleIoo hba,
      ← Function.iterate_succ_apply' (circleMulMap 2)]
    exact h (k + 1) (Nat.succ_pos k)

private lemma mod_periodic_seq {N : ℕ} (hN : 0 < N) {f : ℕ → BinarySymbol}
    (hf : ∀ k, f (k + N) = f k) (k : ℕ) : f k = f (k % N) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < N
    · rw [Nat.mod_eq_of_lt hk]
    · have hNk := not_lt.mp hk
      rw [← Nat.sub_add_cancel hNk, hf, ih _ (by omega), Nat.add_mod_right]

/-- Unconditional opposite-side coding identity: for every Lavaurs leaf $(a, b) \in L_N$,
$I_a^-(a) = I_b^+(b)$. -/
theorem angleCodingMinus_self_eq_angleCodingPlus_self_of_mem_lavaursPairingAt {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) :
    angleCodingMinus a (a : UnitAddCircle) = angleCodingPlus b (b : UnitAddCircle) := by
  have haS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)
  have hbS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_right_mem hab)
  have _hN2 : 2 ≤ N := haS.1
  have hper_a : ∀ k, angleCodingMinus a (a : UnitAddCircle) (k + N) =
      angleCodingMinus a (a : UnitAddCircle) k := fun k ↦ by
    simp [Function.iterate_add_apply, haS.2.2.1]
  have hper_b : ∀ k, angleCodingPlus b (b : UnitAddCircle) (k + N) =
      angleCodingPlus b (b : UnitAddCircle) k := fun k ↦ by
    simp [Function.iterate_add_apply, hbS.2.2.1]
  ext n
  rw [mod_periodic_seq (by omega) hper_a n, mod_periodic_seq (by omega) hper_b n]
  set k := n % N
  have hk_lt : k < N := Nat.mod_lt n (by omega)
  rcases lt_or_eq_of_le (Nat.le_pred_of_lt hk_lt) with hk | hk
  · rw [Nat.pred_eq_sub_one] at hk
    have hka : circleMulMap 2 ((circleMulMap 2)^[k] (a : UnitAddCircle)) ≠ (a : UnitAddCircle) := by
      rw [← Function.iterate_succ_apply' (circleMulMap 2)]
      exact haS.2.2.2 (k + 1) (by omega) (by omega)
    have hkb : circleMulMap 2 ((circleMulMap 2)^[k] (b : UnitAddCircle)) ≠ (b : UnitAddCircle) := by
      rw [← Function.iterate_succ_apply' (circleMulMap 2)]
      exact hbS.2.2.2 (k + 1) (by omega) (by omega)
    have ha_eq := (plusStep_eq_minusStep_iff_circleMulMap_ne a _).mpr hka
    have hb_eq := (plusStep_eq_minusStep_iff_circleMulMap_ne b _).mpr hkb
    have hkne := congr_fun (angleCodingPlus_eq_angleCodingMinus_of_mem_lavaursPairingAt hab) k
    simp only [angleCodingMinus_apply, angleCodingPlus_apply] at hkne ⊢
    exact ha_eq.symm.trans (hkne.trans hb_eq.symm)
  · rw [hk, Nat.pred_eq_sub_one, angleCodingMinus_apply, angleCodingPlus_apply]
    rcases majorLeaf_endpoints_of_mem_lavaursPairingAt hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, minusStep_half, plusStep_half_add_one]
    · rw [ha, hb, minusStep_half_add_one, plusStep_half]

private lemma left_notMem_circleIoo {a b : ℝ} (hba : b - a < 1) :
    (a : UnitAddCircle) ∉ circleIoo a b := by
  rintro ⟨x, ⟨hx1, hx2⟩, hxa⟩
  linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hxa]

private lemma right_notMem_circleIoo {a b : ℝ} (hba : b - a < 1) :
    (b : UnitAddCircle) ∉ circleIoo a b := by
  rintro ⟨x, ⟨hx1, hx2⟩, hxb⟩
  linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hxb]

/-- Orbit-avoidance characterization of the characteristic orbit condition: for every Lavaurs leaf
$(a, b) \in L_N$, `IsCharacteristicOrbit a b` holds iff the forward orbits of $a$ and $b$ avoid the
open arc $(a, b)_{\mathbb{S}}$. -/
theorem isCharacteristicOrbit_iff_orbitAvoidance {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) :
    IsCharacteristicOrbit a b ↔
      ∀ k : ℕ, (circleMulMap 2)^[k] (a : UnitAddCircle) ∉ circleIoo a b ∧
        (circleMulMap 2)^[k] (b : UnitAddCircle) ∉ circleIoo a b := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hba : b - a < 1 := by linarith
  have hdiag := angleCodingMinus_self_eq_angleCodingPlus_self_of_mem_lavaursPairingAt hab
  have hiff_a := angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_circleIoo hbd.2.1 hba
    (a : UnitAddCircle)
  have hiff_b := angleCodingMinus_eq_angleCodingPlus_iff_forall_notMem_circleIoo hbd.2.1 hba
    (b : UnitAddCircle)
  rw [isCharacteristicOrbit_iff]; constructor
  · rintro ⟨h1, h2⟩ k
    cases k with
    | zero =>
      simpa only [Function.iterate_zero_apply] using
        ⟨left_notMem_circleIoo hba, right_notMem_circleIoo hba⟩
    | succ m =>
      exact ⟨hiff_a.mp (hdiag.trans h2) (m + 1) (Nat.succ_pos m),
        hiff_b.mp (h1.symm.trans hdiag) (m + 1) (Nat.succ_pos m)⟩
  · intro hav
    have ha_eq : angleCodingMinus a (a : UnitAddCircle) = angleCodingPlus b (a : UnitAddCircle) :=
      hiff_a.mpr fun m _ ↦ (hav m).1
    have hb_eq : angleCodingMinus a (b : UnitAddCircle) = angleCodingPlus b (b : UnitAddCircle) :=
      hiff_b.mpr fun m _ ↦ (hav m).2
    exact ⟨hdiag.trans hb_eq.symm, hdiag.symm.trans ha_eq⟩

end CharacteristicOrbit

/-! ### Iterated leaves, major and co-major leaves, and orbit leaf family -/

section OrbitLeafFamily

/-- For every Lavaurs leaf $(a, b) \in L_N$ and every $k \in \mathbb{N}$, the iterates
$\sigma^k(a)$ and $\sigma^k(b)$ remain distinct on `UnitAddCircle`. -/
theorem iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (k : ℕ) :
    (circleMulMap 2)^[k] (a : UnitAddCircle) ≠ (circleMulMap 2)^[k] (b : UnitAddCircle) := by
  have haS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)
  have hbS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_right_mem hab)
  have hbd := mem_lavaursPairingAt_bounds hab
  intro heq
  have hN_pos : 0 < N := by omega
  have hkm : k ≤ (k + 1) * N := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hN_pos)
  have hiter_eq : (circleMulMap 2)^[(k + 1) * N] (a : UnitAddCircle) =
      (circleMulMap 2)^[(k + 1) * N] (b : UnitAddCircle) := by
    rw [← Nat.sub_add_cancel hkm, Function.iterate_add_apply, Function.iterate_add_apply, heq]
  have hper : ∀ θ : ℝ, (circleMulMap 2)^[N] (θ : UnitAddCircle) = (θ : UnitAddCircle) →
      (circleMulMap 2)^[(k + 1) * N] (θ : UnitAddCircle) = (θ : UnitAddCircle) := fun θ hθ ↦ by
    have hp : IsPeriodicPt (circleMulMap 2) N (θ : UnitAddCircle) := hθ
    rw [iterate_mul]; exact (hp.iterate (k + 1)).eq
  rw [hper a haS.2.2.1, hper b hbS.2.2.1] at hiter_eq
  linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hiter_eq]

/-- Chord $\sigma^k(\{a, b\}) \in \mathrm{Symm}_2(\mathbb{S})$ at step $k \in \mathbb{N}$ of the
forward orbit of a Lavaurs leaf $(a, b) \in L_N$. -/
def orbitChord {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) (k : ℕ) :
    Symm2 UnitAddCircle :=
  Symm2.mkOfNe (iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab k)

lemma orbitChord_def {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) (k : ℕ) :
    orbitChord hab k =
      Symm2.mkOfNe (iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab k) := by rfl

@[simp, grind =] lemma coe_orbitChord {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N)
    (k : ℕ) :
    (orbitChord hab k : Sym2 UnitAddCircle) =
      s((circleMulMap 2)^[k] (a : UnitAddCircle), (circleMulMap 2)^[k] (b : UnitAddCircle)) := by
  rfl

/-- Periodicity of `orbitChord`: `orbitChord hab (k + N) = orbitChord hab k`. -/
@[simp] theorem orbitChord_add_period {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N)
    (k : ℕ) : orbitChord hab (k + N) = orbitChord hab k := by
  have haS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)
  have hbS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_right_mem hab)
  apply Subtype.ext
  simp only [coe_orbitChord, Function.iterate_add_apply, haS.2.2.1, hbS.2.2.1]

/-- Periodic reduction of `orbitChord`: `orbitChord hab (k % N) = orbitChord hab k`. -/
theorem orbitChord_mod_period {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) (k : ℕ) :
    orbitChord hab (k % N) = orbitChord hab k := by
  have hN : 0 < N := by
    linarith [(mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)).1]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < N
    · rw [Nat.mod_eq_of_lt hk]
    · have hNk := not_lt.mp hk
      conv_rhs => rw [← Nat.sub_add_cancel hNk, orbitChord_add_period]
      rw [← ih (k - N) (by omega), show k % N = (k - N + N) % N by rw [Nat.sub_add_cancel hNk],
        Nat.add_mod_right]

/-- Minor leaf $\ell_1 = \{a, b\} \in \mathrm{Symm}_2(\mathbb{S})$ of $(a, b) \in L_N$. -/
def minorLeaf {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) : Symm2 UnitAddCircle :=
  orbitChord hab 0

lemma minorLeaf_def {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    minorLeaf hab = orbitChord hab 0 := by rfl

@[simp, grind =] lemma coe_minorLeaf {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    (minorLeaf hab : Sym2 UnitAddCircle) = s((a : UnitAddCircle), (b : UnitAddCircle)) := by rfl

/-- $n$-th iterated leaf $\ell_n = \sigma^{n-1}(\{a, b\})$ ($1 \le n \le N$). -/
def iteratedLeaf {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) (n : ℕ) :
    Symm2 UnitAddCircle :=
  orbitChord hab (n - 1)

lemma iteratedLeaf_def {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) (n : ℕ) :
    iteratedLeaf hab n = orbitChord hab (n - 1) := by rfl

@[simp, grind =] lemma iteratedLeaf_one {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    iteratedLeaf hab 1 = minorLeaf hab := by rfl

/-- Major leaf $\ell_0 = \ell_N = \sigma^{N-1}(\{a, b\}) \in \mathrm{Symm}_2(\mathbb{S})$. -/
def majorLeaf {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) : Symm2 UnitAddCircle :=
  orbitChord hab (N - 1)

lemma majorLeaf_def {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    majorLeaf hab = orbitChord hab (N - 1) := by rfl

@[simp, grind =] lemma iteratedLeaf_period {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    iteratedLeaf hab N = majorLeaf hab := by rfl

/-- Co-major leaf $\ell_0' = \ell_0 + 1 / 2 \in \mathrm{Symm}_2(\mathbb{S})$ obtained by
antipodal half-turn translation of the major leaf. -/
noncomputable def coMajorLeaf {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    Symm2 UnitAddCircle :=
  Symm2.map (add_left_injective (((1 / 2 : ℝ) : UnitAddCircle))) (majorLeaf hab)

lemma coMajorLeaf_def {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    coMajorLeaf hab =
      Symm2.map (add_left_injective (((1 / 2 : ℝ) : UnitAddCircle))) (majorLeaf hab) := by rfl

@[simp, grind =] theorem coe_coMajorLeaf {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    (coMajorLeaf hab : Sym2 UnitAddCircle) =
      s((circleMulMap 2)^[N - 1] (a : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle),
        (circleMulMap 2)^[N - 1] (b : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)) := by rfl

/-- Orbit leaf family $\mathcal{L} = \{\ell_0', \ell_0, \ell_1, \dots, \ell_{N-1}\}$ as a subset of
`Symm2 UnitAddCircle`. -/
noncomputable def orbitLeafFamily {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    Set (Symm2 UnitAddCircle) :=
  insert (coMajorLeaf hab) (Set.range (orbitChord hab))

lemma orbitLeafFamily_def {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    orbitLeafFamily hab = insert (coMajorLeaf hab) (Set.range (orbitChord hab)) := by rfl

@[grind =] theorem mem_orbitLeafFamily_iff {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (ℓ : Symm2 UnitAddCircle) :
    ℓ ∈ orbitLeafFamily hab ↔ ℓ = coMajorLeaf hab ∨ ∃ k : ℕ, orbitChord hab k = ℓ := Iff.rfl

/-- Equivalent finite-index description of `orbitLeafFamily hab`:
$\mathcal{L} = \{\ell_0'\} \cup \{\ell_n : 1 \le n \le N\}$. -/
theorem mem_orbitLeafFamily_iff_iteratedLeaf {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (ℓ : Symm2 UnitAddCircle) :
    ℓ ∈ orbitLeafFamily hab ↔
      ℓ = coMajorLeaf hab ∨ ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ iteratedLeaf hab n = ℓ := by
  have hN2 : 2 ≤ N := (mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)).1
  rw [mem_orbitLeafFamily_iff]; refine or_congr_right ⟨?_, fun ⟨n, _, _, hn⟩ ↦ ⟨n - 1, hn⟩⟩
  rintro ⟨k, rfl⟩
  refine ⟨k % N + 1, by omega, by have := Nat.mod_lt k (by omega : 0 < N); omega, ?_⟩
  rw [iteratedLeaf_def, Nat.add_sub_cancel]; exact orbitChord_mod_period hab k

theorem minorLeaf_mem_orbitLeafFamily {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    minorLeaf hab ∈ orbitLeafFamily hab := Or.inr ⟨0, rfl⟩

theorem majorLeaf_mem_orbitLeafFamily {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    majorLeaf hab ∈ orbitLeafFamily hab := Or.inr ⟨N - 1, rfl⟩

theorem coMajorLeaf_mem_orbitLeafFamily {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    coMajorLeaf hab ∈ orbitLeafFamily hab := Or.inl rfl

theorem orbitChord_mem_orbitLeafFamily {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N)
    (k : ℕ) : orbitChord hab k ∈ orbitLeafFamily hab := Or.inr ⟨k, rfl⟩

private lemma majorLeaf_and_coMajorLeaf_explicit {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) :
    ((majorLeaf hab : Sym2 UnitAddCircle) =
        s(((a / 2 : ℝ) : UnitAddCircle), (((b + 1) / 2 : ℝ) : UnitAddCircle)) ∧
      (coMajorLeaf hab : Sym2 UnitAddCircle) =
        s((((a + 1) / 2 : ℝ) : UnitAddCircle), ((b / 2 : ℝ) : UnitAddCircle))) ∨
    ((majorLeaf hab : Sym2 UnitAddCircle) =
        s((((a + 1) / 2 : ℝ) : UnitAddCircle), ((b / 2 : ℝ) : UnitAddCircle)) ∧
      (coMajorLeaf hab : Sym2 UnitAddCircle) =
        s(((a / 2 : ℝ) : UnitAddCircle), (((b + 1) / 2 : ℝ) : UnitAddCircle))) := by
  have hhalf_add : ∀ x : ℝ, ((x / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) =
      (((x + 1) / 2 : ℝ) : UnitAddCircle) := fun x ↦ by
    rw [← AddCircle.coe_add]; congr 1; ring
  have hhalf_add' : ∀ x : ℝ, (((x + 1) / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) =
      ((x / 2 : ℝ) : UnitAddCircle) := fun x ↦ by
    rw [← AddCircle.coe_add, show (x + 1) / 2 + 1 / 2 = x / 2 + (1 : ℤ) by push_cast; ring,
      UnitAddCircle.coe_add_int]
  rcases majorLeaf_endpoints_of_mem_lavaursPairingAt hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    refine ⟨by simp [majorLeaf_def, ha, hb], ?_⟩
    rw [coe_coMajorLeaf, ha, hb, hhalf_add, hhalf_add']
  · right
    refine ⟨by simp [majorLeaf_def, ha, hb], ?_⟩
    rw [coe_coMajorLeaf, ha, hb, hhalf_add', hhalf_add]

end OrbitLeafFamily

/-! ### Wake-piece containment, pairwise unlinkedness, shortest leaf, and $\Pi_0$-avoidance -/

section CharacteristicOrbitProperties

private lemma mem_closure_wakePiece_of_notMem_interior_piZero {a b : ℝ} (hab : a < b)
    (hba : b - a < 1) {θ : UnitAddCircle} (hnot : θ ∉ interior (piZero a b)) :
    θ ∈ closure (wakePiece a b (minusStep a θ)) := by
  have hplus := (minusStep_eq_plusStep_iff_notMem_interior_piZero hab hba θ).mpr hnot
  rw [closure_wakePiece hba]
  cases hc : minusStep a θ with
  | A =>
    have hA1 : θ ∈ circleIoc ((a + 1) / 2) (a / 2 + 1) := (minusStep_eq_A_iff a θ).mp hc
    have hA2 : θ ∈ circleIco ((b + 1) / 2) (b / 2 + 1) :=
      (plusStep_eq_A_iff b θ).mp (hc ▸ hplus).symm
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_circleIoc_iff _ _ _).mp hA1
    obtain ⟨y, ⟨hy1, hy2⟩, hyx⟩ := (mem_circleIco_iff _ _ _).mp hA2
    have hxy : x = y := eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx.symm
    exact ⟨x, ⟨by linarith, hx2⟩, rfl⟩
  | B =>
    have hB1 : θ ∈ circleIoc (a / 2) ((a + 1) / 2) := (minusStep_eq_B_iff a θ).mp hc
    have hB2 : θ ∈ circleIco (b / 2) ((b + 1) / 2) :=
      (plusStep_eq_B_iff b θ).mp (hc ▸ hplus).symm
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_circleIoc_iff _ _ _).mp hB1
    obtain ⟨y, ⟨hy1, hy2⟩, hyx⟩ := (mem_circleIco_iff _ _ _).mp hB2
    have hxy : x = y := eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx.symm
    exact ⟨x, ⟨by linarith, hx2⟩, rfl⟩

/-- Under the characteristic orbit condition, for every $k \in \mathbb{N}$ both endpoints
$\sigma^k(a)$ and $\sigma^k(b)$ belong to the same closed wake piece
$\overline{\mathbb{T}_{c_k}}$ where $c_k = (I_a^-(a))_k$. -/
theorem mem_closure_wakePiece_of_isCharacteristicOrbit {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b) (k : ℕ) :
    (circleMulMap 2)^[k] (a : UnitAddCircle) ∈
        closure (wakePiece a b (angleCodingMinus a (a : UnitAddCircle) k)) ∧
      (circleMulMap 2)^[k] (b : UnitAddCircle) ∈
        closure (wakePiece a b (angleCodingMinus a (a : UnitAddCircle) k)) := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hba : b - a < 1 := by linarith
  have hav := (isCharacteristicOrbit_iff_orbitAvoidance hab).mp hchar
  have hna : (circleMulMap 2)^[k] (a : UnitAddCircle) ∉ interior (piZero a b) := by
    rw [mem_interior_piZero_iff_circleMulMap_mem_circleIoo hba,
      ← Function.iterate_succ_apply' (circleMulMap 2)]
    exact (hav (k + 1)).1
  have hnb : (circleMulMap 2)^[k] (b : UnitAddCircle) ∉ interior (piZero a b) := by
    rw [mem_interior_piZero_iff_circleMulMap_mem_circleIoo hba,
      ← Function.iterate_succ_apply' (circleMulMap 2)]
    exact (hav (k + 1)).2
  have ha_mem := mem_closure_wakePiece_of_notMem_interior_piZero hbd.2.1 hba hna
  have hb_mem := mem_closure_wakePiece_of_notMem_interior_piZero hbd.2.1 hba hnb
  have hceq := congr_fun hchar.1 k
  simp only [angleCodingMinus_apply] at hceq ⊢
  exact ⟨ha_mem, hceq ▸ hb_mem⟩

/-- Endpoint piece containment (`thm:qk-minor-orbit`(2)(ii)): for every $1 \le n \le N - 1$,
both endpoints of $\ell_n = \sigma^{n-1}(\{a, b\})$ belong to $\overline{\mathbb{T}_{k_n}}$,
where $k_n = (I_a^+(a))_{n-1} = (K(a, b))_{n-1}$. -/
theorem endpoints_mem_closure_wakePiece_kneadingWord {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N - 1) :
    (circleMulMap 2)^[n - 1] (a : UnitAddCircle) ∈
        closure (wakePiece a b (angleCodingPlus a (a : UnitAddCircle) (n - 1))) ∧
      (circleMulMap 2)^[n - 1] (b : UnitAddCircle) ∈
        closure (wakePiece a b (angleCodingPlus a (a : UnitAddCircle) (n - 1))) := by
  have haS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)
  have hne : circleMulMap 2 ((circleMulMap 2)^[n - 1] (a : UnitAddCircle)) ≠
      (a : UnitAddCircle) := by
    rw [← Function.iterate_succ_apply' (circleMulMap 2), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn1]
    exact haS.2.2.2 n hn1 (by omega)
  have heq : angleCodingPlus a (a : UnitAddCircle) (n - 1) =
      angleCodingMinus a (a : UnitAddCircle) (n - 1) := by
    rw [angleCodingPlus_apply, angleCodingMinus_apply]
    exact (plusStep_eq_minusStep_iff_circleMulMap_ne a _).mpr hne
  rw [heq]
  exact mem_closure_wakePiece_of_isCharacteristicOrbit hab hchar (n - 1)

private lemma mem_cIcc_of_mem_circleIcc {u v : ℝ} (huv : u < v) (hlen : v - u < 1)
    {z : UnitAddCircle} (hz : z ∈ circleIcc u v) :
    z ∈ Set.cIcc (u : UnitAddCircle) (v : UnitAddCircle) := by
  obtain ⟨x, ⟨hux, hxv⟩, rfl⟩ := (mem_circleIcc_iff u v z).mp hz
  rw [Set.mem_cIcc, Order.Circular.btw_iff_eq_or_sbtw]
  rcases eq_or_lt_of_le hux with rfl | hux'
  · exact Or.inl rfl
  rcases eq_or_lt_of_le hxv with rfl | hxv'
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr (Or.inr ((isPositivelyOrientedTriple_iff_sbtw _ _ _).mp
    ⟨u, x, v, rfl, rfl, rfl, hux', hxv', by linarith⟩)))

private lemma circleIcc_subset_cIcc {u v : ℝ} (huv : u < v) (hlen : v - u < 1) :
    circleIcc u v ⊆ Set.cIcc (u : UnitAddCircle) (v : UnitAddCircle) :=
  fun _ hz ↦ mem_cIcc_of_mem_circleIcc huv hlen hz

private lemma sbtw_circleMulMap_two_of_mem_circleIcc {p q : ℝ} (hlen : q - p < 1 / 2)
    {x y z : UnitAddCircle} (hx : x ∈ circleIcc p q) (hy : y ∈ circleIcc p q)
    (hz : z ∈ circleIcc p q) (hs : sbtw x y z) :
    sbtw (circleMulMap 2 x) (circleMulMap 2 y) (circleMulMap 2 z) := by
  obtain ⟨r₁, hr₁, rfl⟩ := (mem_circleIcc_iff p q x).mp hx
  obtain ⟨r₂, hr₂, rfl⟩ := (mem_circleIcc_iff p q y).mp hy
  obtain ⟨r₃, hr₃, rfl⟩ := (mem_circleIcc_iff p q z).mp hz
  have h12 : r₁ ≠ r₂ := fun h ↦ Order.Circular.ne_left_of_sbtw hs (congrArg _ h)
  have h23 : r₂ ≠ r₃ := fun h ↦ Order.Circular.ne_right_of_sbtw hs (congrArg _ h)
  have h13 : r₁ ≠ r₃ := fun h ↦ Order.Circular.ne_endpoints_of_sbtw hs (congrArg _ h)
  have htri : ∀ u v w : ℝ, u ∈ Icc p q → v ∈ Icc p q → w ∈ Icc p q →
      u < v → v < w → sbtw (u : UnitAddCircle) (v : UnitAddCircle) (w : UnitAddCircle) :=
    fun u v w hu _hv hw huv hvw ↦ (isPositivelyOrientedTriple_iff_sbtw _ _ _).mp
      ⟨u, v, w, rfl, rfl, rfl, huv, hvw, by linarith [hu.1, hw.2]⟩
  have h2tri : ∀ u v w : ℝ, u ∈ Icc p q → v ∈ Icc p q → w ∈ Icc p q →
      u < v → v < w →
      sbtw (circleMulMap 2 (u : UnitAddCircle)) (circleMulMap 2 (v : UnitAddCircle))
        (circleMulMap 2 (w : UnitAddCircle)) := fun u v w hu _hv hw huv hvw ↦ by
    rw [circleMulMap_coe, circleMulMap_coe, circleMulMap_coe]
    exact (isPositivelyOrientedTriple_iff_sbtw _ _ _).mp
      ⟨2 * u, 2 * v, 2 * w, by push_cast; rfl, by push_cast; rfl, by push_cast; rfl,
        by linarith, by linarith, by linarith [hu.1, hw.2]⟩
  rcases lt_or_gt_of_ne h12 with hlt12 | hlt21 <;>
    rcases lt_or_gt_of_ne h23 with hlt23 | hlt32 <;>
    rcases lt_or_gt_of_ne h13 with hlt13 | hlt31
  · exact h2tri r₁ r₂ r₃ hr₁ hr₂ hr₃ hlt12 hlt23
  · linarith
  · exact absurd (htri r₁ r₃ r₂ hr₁ hr₃ hr₂ hlt13 hlt32).cyclic_left (sbtw_asymm hs)
  · exact (h2tri r₃ r₁ r₂ hr₃ hr₁ hr₂ hlt31 hlt12).cyclic_left
  · exact absurd (htri r₂ r₁ r₃ hr₂ hr₁ hr₃ hlt21 hlt13).cyclic_right (sbtw_asymm hs)
  · exact (h2tri r₂ r₃ r₁ hr₂ hr₃ hr₁ hlt23 hlt31).cyclic_right
  · linarith
  · exact absurd (htri r₃ r₂ r₁ hr₃ hr₂ hr₁ hlt32 hlt21) (sbtw_asymm hs)

private lemma areLinked_circleMulMap_two_of_mem_circleIcc {p q : ℝ} (hlen : q - p < 1 / 2)
    {x y z w : UnitAddCircle} (hxy : x ≠ y) (hzw : z ≠ w)
    (hx : x ∈ circleIcc p q) (hy : y ∈ circleIcc p q)
    (hz : z ∈ circleIcc p q) (hw : w ∈ circleIcc p q)
    (hlink : Order.Circular.AreLinked (Symm2.mkOfNe hxy) (Symm2.mkOfNe hzw))
    (hxy' : circleMulMap 2 x ≠ circleMulMap 2 y) (hzw' : circleMulMap 2 z ≠ circleMulMap 2 w) :
    Order.Circular.AreLinked (Symm2.mkOfNe hxy') (Symm2.mkOfNe hzw') := by
  rw [Order.Circular.areLinked_mkOfNe_iff] at hlink ⊢
  rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨sbtw_circleMulMap_two_of_mem_circleIcc hlen hz hx hw h1,
      sbtw_circleMulMap_two_of_mem_circleIcc hlen hw hy hz h2⟩
  · exact Or.inr ⟨sbtw_circleMulMap_two_of_mem_circleIcc hlen hw hx hz h1,
      sbtw_circleMulMap_two_of_mem_circleIcc hlen hz hy hw h2⟩

private lemma areUnlinked_of_mem_same_circleIcc_of_subset_cIcc {u v x y : UnitAddCircle}
    (huv : u ≠ v) (hxy : x ≠ y) {S : Set UnitAddCircle}
    (hS : S ⊆ Set.cIcc u v ∨ S ⊆ Set.cIcc v u) (hx : x ∈ S) (hy : y ∈ S) :
    Order.Circular.AreUnlinked (Symm2.mkOfNe huv) (Symm2.mkOfNe hxy) := by
  rw [Order.Circular.areUnlinked_iff_areUnlinkedSide, Order.Circular.areUnlinkedSide_mkOfNe_iff]
  exact hS.imp (fun h ↦ ⟨h hx, h hy⟩) (fun h ↦ ⟨h hx, h hy⟩)

private lemma areUnlinked_of_mem_disjoint_wakePieces {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    {x y z w : UnitAddCircle} (hxy : x ≠ y) (hzw : z ≠ w)
    (hx : x ∈ closure (wakePieceA a b)) (hy : y ∈ closure (wakePieceA a b))
    (hz : z ∈ closure (wakePieceB a b)) (hw : w ∈ closure (wakePieceB a b)) :
    Order.Circular.AreUnlinked (Symm2.mkOfNe hxy) (Symm2.mkOfNe hzw) := by
  rw [closure_wakePieceA hba] at hx hy; rw [closure_wakePieceB hba] at hz hw
  obtain ⟨r₁, hr₁, rfl⟩ := (mem_circleIcc_iff _ _ _).mp hx
  obtain ⟨r₂, hr₂, rfl⟩ := (mem_circleIcc_iff _ _ _).mp hy
  obtain ⟨s₁, hs₁, rfl⟩ := (mem_circleIcc_iff _ _ _).mp hz
  obtain ⟨s₂, hs₂, rfl⟩ := (mem_circleIcc_iff _ _ _).mp hw
  have hne_r : r₁ ≠ r₂ := fun h ↦ hxy (congrArg _ h)
  have h_in : ∀ u v s : ℝ, u ∈ Icc ((b + 1) / 2) (a / 2 + 1) →
      v ∈ Icc ((b + 1) / 2) (a / 2 + 1) → u < v →
      s ∈ Icc (b / 2) ((a + 1) / 2) → (s : UnitAddCircle) ∈ Set.cIcc (v : UnitAddCircle)
        (u : UnitAddCircle) := fun u v s hu hv huv hs ↦ by
    have hmem : (s : UnitAddCircle) ∈ circleIcc v (u + 1) :=
      ⟨s + 1, ⟨by linarith [hv.2, hs.1], by linarith [hu.1, hs.2]⟩, AddCircle.coe_add_period 1 s⟩
    simpa only [AddCircle.coe_add_period] using
      mem_cIcc_of_mem_circleIcc (u := v) (v := u + 1) (by linarith [hu.1, hv.2]) (by linarith) hmem
  rw [Order.Circular.areUnlinked_iff_areUnlinkedSide, Order.Circular.areUnlinkedSide_mkOfNe_iff]
  rcases lt_or_gt_of_ne hne_r with hlt | hlt
  · exact Or.inr ⟨h_in r₁ r₂ s₁ hr₁ hr₂ hlt hs₁, h_in r₁ r₂ s₂ hr₁ hr₂ hlt hs₂⟩
  · exact Or.inl ⟨h_in r₂ r₁ s₁ hr₂ hr₁ hlt hs₁, h_in r₂ r₁ s₂ hr₂ hr₁ hlt hs₂⟩

private lemma major_coMajor_areUnlinked_wakePiece {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) {ℓ : Symm2 UnitAddCircle}
    (hℓ : ℓ = majorLeaf hab ∨ ℓ = coMajorLeaf hab) {c : BinarySymbol}
    {x y : UnitAddCircle} (hxy : x ≠ y)
    (hx : x ∈ closure (wakePiece a b c)) (hy : y ∈ closure (wakePiece a b c)) :
    Order.Circular.AreUnlinked ℓ (Symm2.mkOfNe hxy) := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hba : b - a < 1 := by linarith
  have hsubA1 : closure (wakePieceA a b) ⊆
      Set.cIcc (((b + 1) / 2 : ℝ) : UnitAddCircle) ((a / 2 : ℝ) : UnitAddCircle) := by
    rw [closure_wakePieceA hba]
    simpa only [AddCircle.coe_add_period] using
      circleIcc_subset_cIcc (u := (b + 1) / 2) (v := a / 2 + 1) (by linarith) (by linarith)
  have hsubB1 : closure (wakePieceB a b) ⊆
      Set.cIcc ((a / 2 : ℝ) : UnitAddCircle) (((b + 1) / 2 : ℝ) : UnitAddCircle) := by
    rw [closure_wakePieceB hba]
    exact (circleIcc_mono (by linarith) (by linarith)).trans
      (circleIcc_subset_cIcc (u := a / 2) (v := (b + 1) / 2) (by linarith) (by linarith))
  have hsubB2 : closure (wakePieceB a b) ⊆
      Set.cIcc ((b / 2 : ℝ) : UnitAddCircle) (((a + 1) / 2 : ℝ) : UnitAddCircle) := by
    rw [closure_wakePieceB hba]
    exact circleIcc_subset_cIcc (u := b / 2) (v := (a + 1) / 2) (by linarith) (by linarith)
  have hsubA2 : closure (wakePieceA a b) ⊆
      Set.cIcc (((a + 1) / 2 : ℝ) : UnitAddCircle) ((b / 2 : ℝ) : UnitAddCircle) := by
    rw [closure_wakePieceA hba]
    simpa only [AddCircle.coe_add_period] using
      (circleIcc_mono (a₂ := (a + 1) / 2) (b₂ := b / 2 + 1) (by linarith) (by linarith)).trans
        (circleIcc_subset_cIcc (u := (a + 1) / 2) (v := b / 2 + 1) (by linarith) (by linarith))
  have hne1 : ((a / 2 : ℝ) : UnitAddCircle) ≠ (((b + 1) / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
    linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) h]
  have hne2 : (((a + 1) / 2 : ℝ) : UnitAddCircle) ≠ ((b / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
    linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) h]
  have hcases : ℓ = Symm2.mkOfNe hne1 ∨ ℓ = Symm2.mkOfNe hne2 := by
    rcases majorLeaf_and_coMajorLeaf_explicit hab with ⟨hm, hcm⟩ | ⟨hm, hcm⟩ <;>
      rcases hℓ with rfl | rfl
    · exact Or.inl (Subtype.ext hm)
    · exact Or.inr (Subtype.ext hcm)
    · exact Or.inr (Subtype.ext hm)
    · exact Or.inl (Subtype.ext hcm)
  rcases hcases with rfl | rfl <;> cases c <;> simp only [wakePiece_A, wakePiece_B] at hx hy
  · exact areUnlinked_of_mem_same_circleIcc_of_subset_cIcc hne1 hxy (Or.inr hsubA1) hx hy
  · exact areUnlinked_of_mem_same_circleIcc_of_subset_cIcc hne1 hxy (Or.inl hsubB1) hx hy
  · exact areUnlinked_of_mem_same_circleIcc_of_subset_cIcc hne2 hxy (Or.inl hsubA2) hx hy
  · exact areUnlinked_of_mem_same_circleIcc_of_subset_cIcc hne2 hxy (Or.inr hsubB2) hx hy

/-- The major leaf $\ell_0$ and co-major leaf $\ell_0'$ are unconditionally unlinked for every
Lavaurs leaf $(a, b) \in L_N$. -/
theorem areUnlinked_majorLeaf_coMajorLeaf {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) :
    Order.Circular.AreUnlinked (majorLeaf hab) (coMajorLeaf hab) := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hba : b - a < 1 := by linarith
  have hne2 : (((a + 1) / 2 : ℝ) : UnitAddCircle) ≠ ((b / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
    linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) h]
  have hne1 : ((a / 2 : ℝ) : UnitAddCircle) ≠ (((b + 1) / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
    linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) h]
  have hA : ((a / 2 : ℝ) : UnitAddCircle) ∈ closure (wakePieceA a b) ∧
      (((b + 1) / 2 : ℝ) : UnitAddCircle) ∈ closure (wakePieceA a b) := by
    rw [closure_wakePieceA hba]
    exact ⟨⟨a / 2 + 1, ⟨by linarith, le_rfl⟩, AddCircle.coe_add_period 1 _⟩,
      ⟨(b + 1) / 2, ⟨le_rfl, by linarith⟩, rfl⟩⟩
  have hB : (((a + 1) / 2 : ℝ) : UnitAddCircle) ∈ closure (wakePieceB a b) ∧
      ((b / 2 : ℝ) : UnitAddCircle) ∈ closure (wakePieceB a b) := by
    rw [closure_wakePieceB hba]
    exact ⟨⟨(a + 1) / 2, ⟨by linarith, le_rfl⟩, rfl⟩, ⟨b / 2, ⟨le_rfl, by linarith⟩, rfl⟩⟩
  rcases majorLeaf_and_coMajorLeaf_explicit hab with ⟨hm, hcm⟩ | ⟨hm, hcm⟩
  · rw [show majorLeaf hab = Symm2.mkOfNe hne1 from Subtype.ext hm,
      show coMajorLeaf hab = Symm2.mkOfNe hne2 from Subtype.ext hcm]
    exact areUnlinked_of_mem_disjoint_wakePieces hbd.2.1 hba hne1 hne2 hA.1 hA.2 hB.1 hB.2
  · rw [show majorLeaf hab = Symm2.mkOfNe hne2 from Subtype.ext hm,
      show coMajorLeaf hab = Symm2.mkOfNe hne1 from Subtype.ext hcm]
    exact (areUnlinked_of_mem_disjoint_wakePieces hbd.2.1 hba hne1 hne2 hA.1 hA.2 hB.1 hB.2).symm

/-- Pairwise unlinkedness (`thm:qk-minor-orbit`(2)(iii)): under the characteristic orbit condition,
the orbit leaf family $\mathcal{L} = \{\ell_0', \ell_0, \ell_1, \dots, \ell_{N-1}\}$ is pairwise
unlinked in `Symm2 UnitAddCircle`. -/
theorem isPairwiseUnlinked_orbitLeafFamily {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b) :
    Order.Circular.IsPairwiseUnlinked (orbitLeafFamily hab) := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hba : b - a < 1 := by linarith
  have hN2 : 2 ≤ N := (mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)).1
  have h_major : ∀ k : ℕ, Order.Circular.AreUnlinked (majorLeaf hab) (orbitChord hab k) :=
    fun k ↦ by
      obtain ⟨ha, hb⟩ := mem_closure_wakePiece_of_isCharacteristicOrbit hab hchar k
      exact major_coMajor_areUnlinked_wakePiece hab (Or.inl rfl) _ ha hb
  have h_coMajor : ∀ k : ℕ, Order.Circular.AreUnlinked (coMajorLeaf hab) (orbitChord hab k) :=
    fun k ↦ by
      obtain ⟨ha, hb⟩ := mem_closure_wakePiece_of_isCharacteristicOrbit hab hchar k
      exact major_coMajor_areUnlinked_wakePiece hab (Or.inr rfl) _ ha hb
  have h_step : ∀ k₁ k₂ : ℕ, Order.Circular.AreLinked (orbitChord hab k₁) (orbitChord hab k₂) →
      Order.Circular.AreLinked (orbitChord hab (k₁ + 1)) (orbitChord hab (k₂ + 1)) := by
    intro k₁ k₂ hlink
    obtain ⟨ha₁, hb₁⟩ := mem_closure_wakePiece_of_isCharacteristicOrbit hab hchar k₁
    obtain ⟨ha₂, hb₂⟩ := mem_closure_wakePiece_of_isCharacteristicOrbit hab hchar k₂
    have hsame : angleCodingMinus a (a : UnitAddCircle) k₁ =
        angleCodingMinus a (a : UnitAddCircle) k₂ := by
      by_contra hne
      cases hc₁ : angleCodingMinus a (a : UnitAddCircle) k₁ <;>
        cases hc₂ : angleCodingMinus a (a : UnitAddCircle) k₂
      · exact hne (hc₁.trans hc₂.symm)
      · rw [hc₁, wakePiece_A] at ha₁ hb₁; rw [hc₂, wakePiece_B] at ha₂ hb₂
        exact hlink (areUnlinked_of_mem_disjoint_wakePieces hbd.2.1 hba _ _ ha₁ hb₁ ha₂ hb₂)
      · rw [hc₁, wakePiece_B] at ha₁ hb₁; rw [hc₂, wakePiece_A] at ha₂ hb₂
        exact hlink (areUnlinked_of_mem_disjoint_wakePieces hbd.2.1 hba _ _ ha₂ hb₂ ha₁ hb₁).symm
      · exact hne (hc₁.trans hc₂.symm)
    rw [← hsame] at ha₂ hb₂
    have hlen : ∀ c : BinarySymbol,
        (match c with | .A => (a / 2 + 1) - (b + 1) / 2 | .B => (a + 1) / 2 - b / 2) < 1 / 2 :=
      fun c ↦ by cases c <;> linarith
    cases hc : angleCodingMinus a (a : UnitAddCircle) k₁ with
    | A =>
      rw [hc, wakePiece_A, closure_wakePieceA hba] at ha₁ hb₁ ha₂ hb₂
      have h' := areLinked_circleMulMap_two_of_mem_circleIcc (hlen .A) _ _ ha₁ hb₁ ha₂ hb₂ hlink
        (by simpa only [← Function.iterate_succ_apply' (circleMulMap 2)] using
          iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab (k₁ + 1))
        (by simpa only [← Function.iterate_succ_apply' (circleMulMap 2)] using
          iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab (k₂ + 1))
      simpa only [orbitChord_def, Function.iterate_succ_apply'] using h'
    | B =>
      rw [hc, wakePiece_B, closure_wakePieceB hba] at ha₁ hb₁ ha₂ hb₂
      have h' := areLinked_circleMulMap_two_of_mem_circleIcc (hlen .B) _ _ ha₁ hb₁ ha₂ hb₂ hlink
        (by simpa only [← Function.iterate_succ_apply' (circleMulMap 2)] using
          iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab (k₁ + 1))
        (by simpa only [← Function.iterate_succ_apply' (circleMulMap 2)] using
          iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab (k₂ + 1))
      simpa only [orbitChord_def, Function.iterate_succ_apply'] using h'
  have h_iter : ∀ t k₁ k₂ : ℕ, Order.Circular.AreLinked (orbitChord hab k₁) (orbitChord hab k₂) →
      Order.Circular.AreLinked (orbitChord hab (k₁ + t)) (orbitChord hab (k₂ + t)) := fun t ↦ by
    induction t with
    | zero => intro _ _ h; simpa using h
    | succ t ih => intro k₁ k₂ h; simpa [Nat.add_assoc] using h_step (k₁ + t) (k₂ + t) (ih k₁ k₂ h)
  have h_chords : ∀ k₁ k₂ : ℕ,
      Order.Circular.AreUnlinked (orbitChord hab k₁) (orbitChord hab k₂) := by
    intro k₁ k₂
    rw [← orbitChord_mod_period hab k₁, ← orbitChord_mod_period hab k₂]
    by_contra hnot
    have hlink : Order.Circular.AreLinked (orbitChord hab (k₁ % N)) (orbitChord hab (k₂ % N)) :=
      hnot
    have hlt2 : k₂ % N < N := Nat.mod_lt k₂ (by omega)
    have hlink' := h_iter (N - 1 - k₂ % N) (k₁ % N) (k₂ % N) hlink
    rw [show k₂ % N + (N - 1 - k₂ % N) = N - 1 by omega] at hlink'
    exact hlink' (h_major (k₁ % N + (N - 1 - k₂ % N))).symm
  rintro p hp q hq
  rcases (mem_orbitLeafFamily_iff hab p).mp hp with rfl | ⟨k₁, rfl⟩ <;>
    rcases (mem_orbitLeafFamily_iff hab q).mp hq with rfl | ⟨k₂, rfl⟩
  · exact Order.Circular.AreUnlinked.refl _
  · exact h_coMajor k₂
  · exact (h_coMajor k₁).symm
  · exact h_chords k₁ k₂

private lemma dist_circleMulMap_two_eq_min {p q : ℝ} (hlen : q - p < 1 / 2)
    {x y : UnitAddCircle} (hx : x ∈ circleIcc p q) (hy : y ∈ circleIcc p q) :
    dist (circleMulMap 2 x) (circleMulMap 2 y) = min (2 * dist x y) (1 - 2 * dist x y) := by
  obtain ⟨r₁, hr₁, rfl⟩ := (mem_circleIcc_iff p q x).mp hx
  obtain ⟨r₂, hr₂, rfl⟩ := (mem_circleIcc_iff p q y).mp hy
  have habs_lt : |r₁ - r₂| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [hr₁.1, hr₂.2], by linarith [hr₁.2, hr₂.1]⟩
  have hdist : dist (r₁ : UnitAddCircle) (r₂ : UnitAddCircle) = |r₁ - r₂| :=
    UnitAddCircle.dist_coe_eq_abs_of_le_half habs_lt.le
  rw [circleMulMap_coe, circleMulMap_coe, hdist]
  have hdiff : |(2 : ℝ) * r₁ - 2 * r₂| = 2 * |r₁ - r₂| := by
    rw [show (2 : ℝ) * r₁ - 2 * r₂ = 2 * (r₁ - r₂) by ring, abs_mul, abs_of_pos (by norm_num)]
  have _h2lt : 2 * |r₁ - r₂| < 1 := by linarith
  rcases le_or_gt (2 * |r₁ - r₂|) (1 / 2) with hle | hgt
  · rw [min_eq_left (by linarith)]
    have := UnitAddCircle.dist_coe_eq_abs_of_le_half (x := (2 : ℝ) * r₁) (y := (2 : ℝ) * r₂)
      (by linarith)
    simpa [hdiff] using this
  · rw [min_eq_right (by linarith)]
    rcases le_total r₂ r₁ with h21 | h12
    · have habs : |r₁ - r₂| = r₁ - r₂ := abs_of_nonneg (sub_nonneg.mpr h21)
      have hshift : (((2 : ℝ) * r₁ : ℝ) : UnitAddCircle) =
          (((2 : ℝ) * r₁ - 1 : ℝ) : UnitAddCircle) := by
        simpa using (UnitAddCircle.coe_sub_int (2 * r₁) 1).symm
      rw [Nat.cast_ofNat, hshift, UnitAddCircle.dist_coe_eq_abs_of_le_half
        (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
      linarith
    · have habs : |r₁ - r₂| = r₂ - r₁ := by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr h12)
      have hshift : (((2 : ℝ) * r₂ : ℝ) : UnitAddCircle) =
          (((2 : ℝ) * r₂ - 1 : ℝ) : UnitAddCircle) := by
        simpa using (UnitAddCircle.coe_sub_int (2 * r₂) 1).symm
      rw [Nat.cast_ofNat, hshift, UnitAddCircle.dist_coe_eq_abs_of_le_half
        (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]
      linarith

/-- Shortest-leaf length (`thm:qk-minor-orbit`(2)(i)): under the characteristic orbit condition,
for every $k \in \mathbb{N}$ one has $b - a \le d(\sigma^k(a), \sigma^k(b))$. -/
theorem dist_minorLeaf_le_iterate_of_isCharacteristicOrbit {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b) (k : ℕ) :
    b - a ≤ dist ((circleMulMap 2)^[k] (a : UnitAddCircle))
      ((circleMulMap 2)^[k] (b : UnitAddCircle)) := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have _hba13 : b - a ≤ 1 / 3 := sub_le_one_third_of_mem_lavaursPairingAt hab
  have hba : b - a < 1 := by linarith
  have haS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)
  have hbS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_right_mem hab)
  have _hN2 : 2 ≤ N := haS.1
  let d : ℕ → ℝ := fun j ↦
    dist ((circleMulMap 2)^[j] (a : UnitAddCircle)) ((circleMulMap 2)^[j] (b : UnitAddCircle))
  have hd_pos : ∀ j, 0 < d j := fun j ↦
    dist_pos.mpr (iterate_circleMulMap_two_coe_ne_of_mem_lavaursPairingAt hab j)
  have hd_per : ∀ j, d (j + N) = d j := fun j ↦ by
    simp only [d, Function.iterate_add_apply, haS.2.2.1, hbS.2.2.1]
  have hd_step : ∀ j, d (j + 1) ≥ min (2 * d j) (b - a) := fun j ↦ by
    obtain ⟨ha, hb⟩ := mem_closure_wakePiece_of_isCharacteristicOrbit hab hchar j
    have hdiam : d j ≤ (1 - (b - a)) / 2 := by
      cases hc : angleCodingMinus a (a : UnitAddCircle) j with
      | A =>
        rw [hc, wakePiece_A, closure_wakePieceA hba] at ha hb
        have hle := Metric.dist_le_diam_of_mem (isCompact_circleIcc _ _).isBounded ha hb
        rw [diam_circleIcc_of_le_half (by linarith) (by linarith)] at hle
        linarith
      | B =>
        rw [hc, wakePiece_B, closure_wakePieceB hba] at ha hb
        have hle := Metric.dist_le_diam_of_mem (isCompact_circleIcc _ _).isBounded ha hb
        rw [diam_circleIcc_of_le_half (by linarith) (by linarith)] at hle
        linarith
    have hmin : d (j + 1) = min (2 * d j) (1 - 2 * d j) := by
      simp only [d, Function.iterate_succ_apply']
      cases hc : angleCodingMinus a (a : UnitAddCircle) j with
      | A =>
        rw [hc, wakePiece_A, closure_wakePieceA hba] at ha hb
        exact dist_circleMulMap_two_eq_min (by linarith) ha hb
      | B =>
        rw [hc, wakePiece_B, closure_wakePieceB hba] at ha hb
        exact dist_circleMulMap_two_eq_min (by linarith) ha hb
    rw [hmin]
    exact min_le_min_left _ (by linarith)
  have hd_mod : ∀ j, d j = d (j % N) := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < N
      · rw [Nat.mod_eq_of_lt hj]
      · have hNj := not_lt.mp hj
        rw [← Nat.sub_add_cancel hNj, hd_per, ih _ (by omega), Nat.add_mod_right]
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k₀, _, hk₀_min⟩ := (Finset.range N).exists_min_image d hne
  have hmin_ge : b - a ≤ d k₀ := by
    by_contra hlt
    push Not at hlt
    have hgrow : ∀ t : ℕ, 1 ≤ t → d k₀ < d (k₀ + t) := fun t ht ↦ by
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero =>
          have hs := hd_step k₀
          have h2 : d k₀ < 2 * d k₀ := by linarith [hd_pos k₀]
          exact lt_of_lt_of_le (lt_min h2 hlt) hs
        | succ m =>
          have hprev := ih (Nat.succ_pos m)
          have hs := hd_step (k₀ + (m + 1))
          have h2 : d k₀ < 2 * d (k₀ + (m + 1)) := by linarith [hd_pos (k₀ + (m + 1))]
          simpa only [Nat.add_assoc] using lt_of_lt_of_le (lt_min h2 hlt) hs
    have hNgt := hgrow N (by omega)
    rw [hd_per] at hNgt
    exact lt_irrefl _ hNgt
  calc b - a ≤ d k₀ := hmin_ge
    _ ≤ d (k % N) := hk₀_min (k % N) (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
    _ = d k := (hd_mod k).symm

/-- The minor leaf has length equal to $b - a$. -/
theorem dist_minorLeaf_eq_sub {N : ℕ} {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt N) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) = b - a := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have h13 := sub_le_one_third_of_mem_lavaursPairingAt hab
  rw [UnitAddCircle.dist_coe_eq_abs_of_le_half
    (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith),
    abs_sub_comm, abs_of_nonneg (by linarith)]

/-- The co-major leaf $\ell_0'$ also has length at least $b - a$. -/
theorem dist_minorLeaf_le_coMajorLeaf_of_isCharacteristicOrbit {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b) :
    b - a ≤ dist ((circleMulMap 2)^[N - 1] (a : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle))
      ((circleMulMap 2)^[N - 1] (b : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)) := by
  rw [dist_add_right]
  exact dist_minorLeaf_le_iterate_of_isCharacteristicOrbit hab hchar (N - 1)

/-- Every leaf in $\mathcal{L}$ has length at least $b - a$, so the minor leaf $\ell_1$ is a
shortest leaf in $\mathcal{L}$. -/
theorem dist_minorLeaf_le_of_mem_orbitLeafFamily {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b)
    {ℓ : Symm2 UnitAddCircle} (hℓ : ℓ ∈ orbitLeafFamily hab) {x y : UnitAddCircle}
    (hxy : (ℓ : Sym2 UnitAddCircle) = s(x, y)) : b - a ≤ dist x y := by
  rcases (mem_orbitLeafFamily_iff hab ℓ).mp hℓ with rfl | ⟨k, rfl⟩
  · rw [coe_coMajorLeaf] at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dist_minorLeaf_le_coMajorLeaf_of_isCharacteristicOrbit hab hchar
    · rw [dist_comm]; exact dist_minorLeaf_le_coMajorLeaf_of_isCharacteristicOrbit hab hchar
  · rw [coe_orbitChord] at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dist_minorLeaf_le_iterate_of_isCharacteristicOrbit hab hchar k
    · rw [dist_comm]; exact dist_minorLeaf_le_iterate_of_isCharacteristicOrbit hab hchar k

/-- Disjointness from $\mathrm{int}(\Pi_0(a, b))$ (`thm:qk-minor-orbit`(2)(iv), part 1):
under the characteristic orbit condition, no endpoint of any leaf in $\mathcal{L}$ lies in
$\mathrm{int}(\Pi_0(a, b))$. -/
theorem endpoints_notMem_interior_piZero_of_mem_orbitLeafFamily {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b)
    {ℓ : Symm2 UnitAddCircle} (hℓ : ℓ ∈ orbitLeafFamily hab) {z : UnitAddCircle}
    (hz : z ∈ (ℓ : Sym2 UnitAddCircle)) : z ∉ interior (piZero a b) := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hba : b - a < 1 := by linarith
  have hav := (isCharacteristicOrbit_iff_orbitAvoidance hab).mp hchar
  rcases (mem_orbitLeafFamily_iff hab ℓ).mp hℓ with rfl | ⟨k, rfl⟩
  · have h_end : z = ((a / 2 : ℝ) : UnitAddCircle) ∨ z = (((b + 1) / 2 : ℝ) : UnitAddCircle) ∨
        z = (((a + 1) / 2 : ℝ) : UnitAddCircle) ∨ z = ((b / 2 : ℝ) : UnitAddCircle) := by
      rcases majorLeaf_and_coMajorLeaf_explicit hab with ⟨_, hcm⟩ | ⟨_, hcm⟩ <;>
        rw [hcm, Sym2.mem_iff] at hz <;> tauto
    rw [mem_interior_piZero_iff_circleMulMap_mem_circleIoo hba]
    have hmul : ∀ u : ℝ, circleMulMap 2 ((u / 2 : ℝ) : UnitAddCircle) = (u : UnitAddCircle) :=
      fun u ↦ by rw [circleMulMap_coe]; congr 1; push_cast; ring
    have hmul' : ∀ u : ℝ,
        circleMulMap 2 (((u + 1) / 2 : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := fun u ↦ by
        rw [circleMulMap_coe, show ((2 : ℕ) : ℝ) * ((u + 1) / 2) = u + (1 : ℤ) by push_cast; ring,
          UnitAddCircle.coe_add_int]
    rcases h_end with rfl | rfl | rfl | rfl
    · rw [hmul]; exact left_notMem_circleIoo hba
    · rw [hmul']; exact right_notMem_circleIoo hba
    · rw [hmul']; exact left_notMem_circleIoo hba
    · rw [hmul]; exact right_notMem_circleIoo hba
  · rw [coe_orbitChord, Sym2.mem_iff] at hz
    rw [mem_interior_piZero_iff_circleMulMap_mem_circleIoo hba]
    rcases hz with rfl | rfl
    · rw [← Function.iterate_succ_apply' (circleMulMap 2)]; exact (hav (k + 1)).1
    · rw [← Function.iterate_succ_apply' (circleMulMap 2)]; exact (hav (k + 1)).2

/-- No leaf in $\mathcal{L}$ has both endpoints in the left component $[a/2, b/2]_{\mathbb{S}}$
of $\Pi_0(a, b)$ (`thm:qk-minor-orbit`(2)(iv), part 2a). -/
theorem not_both_endpoints_mem_piZero_left_of_mem_orbitLeafFamily {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b)
    {ℓ : Symm2 UnitAddCircle} (hℓ : ℓ ∈ orbitLeafFamily hab) {x y : UnitAddCircle}
    (hxy : (ℓ : Sym2 UnitAddCircle) = s(x, y)) :
    ¬ (x ∈ circleIcc (a / 2) (b / 2) ∧ y ∈ circleIcc (a / 2) (b / 2)) := by
  rintro ⟨hx, hy⟩
  have hbd := mem_lavaursPairingAt_bounds hab
  have _h13 := sub_le_one_third_of_mem_lavaursPairingAt hab
  have hge := dist_minorLeaf_le_of_mem_orbitLeafFamily hab hchar hℓ hxy
  have hle := Metric.dist_le_diam_of_mem (isCompact_circleIcc (a / 2) (b / 2)).isBounded hx hy
  rw [diam_circleIcc_of_le_half (by linarith) (by linarith)] at hle
  linarith

/-- No leaf in $\mathcal{L}$ has both endpoints in the right component
$[(a + 1)/2, (b + 1)/2]_{\mathbb{S}}$ of $\Pi_0(a, b)$ (`thm:qk-minor-orbit`(2)(iv), part 2b). -/
theorem not_both_endpoints_mem_piZero_right_of_mem_orbitLeafFamily {N : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt N) (hchar : IsCharacteristicOrbit a b)
    {ℓ : Symm2 UnitAddCircle} (hℓ : ℓ ∈ orbitLeafFamily hab) {x y : UnitAddCircle}
    (hxy : (ℓ : Sym2 UnitAddCircle) = s(x, y)) :
    ¬ (x ∈ circleIcc ((a + 1) / 2) ((b + 1) / 2) ∧ y ∈ circleIcc ((a + 1) / 2) ((b + 1) / 2)) := by
  rintro ⟨hx, hy⟩
  have hbd := mem_lavaursPairingAt_bounds hab
  have _h13 := sub_le_one_third_of_mem_lavaursPairingAt hab
  have hge := dist_minorLeaf_le_of_mem_orbitLeafFamily hab hchar hℓ hxy
  have hle := Metric.dist_le_diam_of_mem
    (isCompact_circleIcc ((a + 1) / 2) ((b + 1) / 2)).isBounded hx hy
  rw [diam_circleIcc_of_le_half (by linarith) (by linarith)] at hle
  linarith

end CharacteristicOrbitProperties

/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma notMem_circleIoo_of_le_or_ge {a b x : ℝ} (h0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (h : x ≤ a ∨ b ≤ x) : (x : UnitAddCircle) ∉ circleIoo a b := by
  rintro ⟨y, ⟨hy1, hy2⟩, hyx⟩
  have heq : y = x := eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx
  rcases h with h | h <;> linarith

private lemma iterate_circleMulMap_two_mod {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hper : (circleMulMap 2)^[N] (x : UnitAddCircle) = (x : UnitAddCircle)) (k : ℕ) :
    (circleMulMap 2)^[k] (x : UnitAddCircle) = (circleMulMap 2)^[k % N] (x : UnitAddCircle) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < N
    · rw [Nat.mod_eq_of_lt hk]
    · have hNk := not_lt.mp hk
      rw [← Nat.sub_add_cancel hNk, Function.iterate_add_apply, hper, ih _ (by omega),
        Nat.add_mod_right]

private lemma pair_notMem_circleIoo {a b x y : ℝ} (h0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hx : x ≤ a ∨ b ≤ x)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (hy : y ≤ a ∨ b ≤ y) :
    (x : UnitAddCircle) ∉ circleIoo a b ∧ (y : UnitAddCircle) ∉ circleIoo a b :=
  ⟨notMem_circleIoo_of_le_or_ge h0 hb1 hx0 hx1 hx,
   notMem_circleIoo_of_le_or_ge h0 hb1 hy0 hy1 hy⟩

private lemma mod_lt_of_pos {k N : ℕ} (hN : 0 < N) : k % N < N := Nat.mod_lt k hN

/-- Positive witness: Basilica $(1 / 3, 2 / 3) \in L_2$ satisfies `IsCharacteristicOrbit`. -/
theorem isCharacteristicOrbit_basilica : IsCharacteristicOrbit (1 / 3) (2 / 3) := by
  rw [isCharacteristicOrbit_iff_orbitAvoidance basilica_mem_lavaursPairingAt_two]
  have haS := mem_minPeriodAngles_iff.mp
    (mem_lavaursPairingAt_left_mem basilica_mem_lavaursPairingAt_two)
  have hbS := mem_minPeriodAngles_iff.mp
    (mem_lavaursPairingAt_right_mem basilica_mem_lavaursPairingAt_two)
  intro k
  rw [iterate_circleMulMap_two_mod (by omega) haS.2.2.1 k,
    iterate_circleMulMap_two_mod (by omega) hbS.2.2.1 k]
  have h1 : circleMulMap 2 ((1 / 3 : ℝ) : UnitAddCircle) = ((2 / 3 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_coe]; congr 1; norm_num
  have h2 : circleMulMap 2 ((2 / 3 : ℝ) : UnitAddCircle) = ((1 / 3 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_coe, show ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = (1 / 3 : ℝ) + (1 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]
  have hmod := mod_lt_of_pos (k := k) (by omega : 0 < 2)
  interval_cases (k % 2)
  · simp only [Function.iterate_zero_apply]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl le_rfl) (by norm_num) (by norm_num) (Or.inr le_rfl)
  · simp only [Function.iterate_one, h1, h2]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr le_rfl) (by norm_num) (by norm_num) (Or.inl le_rfl)

/-- Positive witness: Rabbit $(1 / 7, 2 / 7) \in L_3$ satisfies `IsCharacteristicOrbit`. -/
theorem isCharacteristicOrbit_rabbit : IsCharacteristicOrbit (1 / 7) (2 / 7) := by
  rw [isCharacteristicOrbit_iff_orbitAvoidance rabbit_mem_lavaursPairingAt_three]
  have haS := mem_minPeriodAngles_iff.mp
    (mem_lavaursPairingAt_left_mem rabbit_mem_lavaursPairingAt_three)
  have hbS := mem_minPeriodAngles_iff.mp
    (mem_lavaursPairingAt_right_mem rabbit_mem_lavaursPairingAt_three)
  intro k
  rw [iterate_circleMulMap_two_mod (by omega) haS.2.2.1 k,
    iterate_circleMulMap_two_mod (by omega) hbS.2.2.1 k]
  have ha1 : (circleMulMap 2)^[1] ((1 / 7 : ℝ) : UnitAddCircle) =
      ((2 / 7 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_one, circleMulMap_coe]; congr 1; norm_num
  have ha2 : (circleMulMap 2)^[2] ((1 / 7 : ℝ) : UnitAddCircle) =
      ((4 / 7 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_iterate, circleMulMap_coe]; congr 1; norm_num
  have hb1 : (circleMulMap 2)^[1] ((2 / 7 : ℝ) : UnitAddCircle) =
      ((4 / 7 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_one, circleMulMap_coe]; congr 1; norm_num
  have hb2 : (circleMulMap 2)^[2] ((2 / 7 : ℝ) : UnitAddCircle) =
      ((1 / 7 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_iterate, circleMulMap_coe,
      show ((2 ^ 2 : ℕ) : ℝ) * (2 / 7 : ℝ) = (1 / 7 : ℝ) + (1 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]
  have hmod := mod_lt_of_pos (k := k) (by omega : 0 < 3)
  interval_cases (k % 3)
  · simp only [Function.iterate_zero_apply]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl le_rfl) (by norm_num) (by norm_num) (Or.inr le_rfl)
  · rw [ha1, hb1]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr le_rfl) (by norm_num) (by norm_num) (Or.inr (by norm_num))
  · rw [ha2, hb2]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) (by norm_num) (by norm_num) (Or.inl le_rfl)

/-- Positive witness: Airplane $(3 / 7, 4 / 7) \in L_3$ satisfies `IsCharacteristicOrbit`. -/
theorem isCharacteristicOrbit_airplane : IsCharacteristicOrbit (3 / 7) (4 / 7) := by
  rw [isCharacteristicOrbit_iff_orbitAvoidance airplane_mem_lavaursPairingAt_three]
  have haS := mem_minPeriodAngles_iff.mp
    (mem_lavaursPairingAt_left_mem airplane_mem_lavaursPairingAt_three)
  have hbS := mem_minPeriodAngles_iff.mp
    (mem_lavaursPairingAt_right_mem airplane_mem_lavaursPairingAt_three)
  intro k
  rw [iterate_circleMulMap_two_mod (by omega) haS.2.2.1 k,
    iterate_circleMulMap_two_mod (by omega) hbS.2.2.1 k]
  have ha1 : (circleMulMap 2)^[1] ((3 / 7 : ℝ) : UnitAddCircle) =
      ((6 / 7 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_one, circleMulMap_coe]; congr 1; norm_num
  have ha2 : (circleMulMap 2)^[2] ((3 / 7 : ℝ) : UnitAddCircle) =
      ((5 / 7 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_iterate, circleMulMap_coe,
      show ((2 ^ 2 : ℕ) : ℝ) * (3 / 7 : ℝ) = (5 / 7 : ℝ) + (1 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]
  have hb1 : (circleMulMap 2)^[1] ((4 / 7 : ℝ) : UnitAddCircle) =
      ((1 / 7 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_one, circleMulMap_coe,
      show ((2 : ℕ) : ℝ) * (4 / 7 : ℝ) = (1 / 7 : ℝ) + (1 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]
  have hb2 : (circleMulMap 2)^[2] ((4 / 7 : ℝ) : UnitAddCircle) =
      ((2 / 7 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_iterate, circleMulMap_coe,
      show ((2 ^ 2 : ℕ) : ℝ) * (4 / 7 : ℝ) = (2 / 7 : ℝ) + (2 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]
  have hmod := mod_lt_of_pos (k := k) (by omega : 0 < 3)
  interval_cases (k % 3)
  · simp only [Function.iterate_zero_apply]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl le_rfl) (by norm_num) (by norm_num) (Or.inr le_rfl)
  · rw [ha1, hb1]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  · rw [ha2, hb2]
    exact pair_notMem_circleIoo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- Negative witness: the non-characteristic pair $(1 / 7, 3 / 7)$ fails `IsCharacteristicOrbit`
(indeed $(I_{1/7}^-(1/7))_1 = B \ne A = (I_{1/7}^-(3/7))_1$). -/
private theorem not_isCharacteristicOrbit_witness : ¬ IsCharacteristicOrbit (1 / 7) (3 / 7) := by
  rintro ⟨h1, _⟩
  have h1' := congr_fun h1 1
  simp only [angleCodingMinus_apply, Function.iterate_one] at h1'
  have ha1 : minusStep (1 / 7) (circleMulMap 2 ((1 / 7 : ℝ) : UnitAddCircle)) = .B := by
    rw [circleMulMap_coe, minusStep_eq_B_iff, mem_circleIoc_iff]
    exact ⟨2 / 7, ⟨by norm_num, by norm_num⟩, by congr 1; norm_num⟩
  have hb1 : minusStep (1 / 7) (circleMulMap 2 ((3 / 7 : ℝ) : UnitAddCircle)) = .A := by
    rw [circleMulMap_coe, minusStep_eq_A_iff, mem_circleIoc_iff]
    exact ⟨6 / 7, ⟨by norm_num, by norm_num⟩, by congr 1; norm_num⟩
  rw [ha1, hb1] at h1'
  exact absurd h1' (by decide)

end NonVacuityWitnesses

end PaperLib.Dynamics
