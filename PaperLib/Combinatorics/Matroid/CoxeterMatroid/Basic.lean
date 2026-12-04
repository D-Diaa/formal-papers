module

public import TauCeti.GroupTheory.Coxeter.LongestElement

import TauCeti.GroupTheory.Perm.Coxeter
import PaperLib.Combinatorics.CoxeterPoset.WeakLattice

/-!
# General Coxeter Matroids on Coxeter Systems

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`, and let `J : Set B` be a parabolic index set. A nonempty subset `X : Set W` of minimal coset
representatives `W^J` is a **Coxeter matroid** (`PaperLib.CoxeterSystem.IsCoxeterMatroid cs J X`,
Borovik–Gel'fand–White) when for every `w : W` the shifted coset projection
`cs.minimalCosetRep J '' ((w * ·) '' X)` admits a greatest element (equivalently, a unique
greatest element) under the strong Bruhat order `cs.BruhatLE`.

## Main definitions

- `PaperLib.CoxeterSystem.IsCoxeterMatroid`: the Gale/Bruhat-maximality axiom defining Coxeter
  matroids on `W^J`.
- `PaperLib.CoxeterSystem.underlyingFlagMatroid`: the parabolic lift `X · W_J` of `X` to
  `W = W^∅`.

## Main results

- `PaperLib.CoxeterSystem.isCoxeterMatroid_def`, `PaperLib.CoxeterSystem.isCoxeterMatroid_iff`,
  `PaperLib.CoxeterSystem.IsCoxeterMatroid.nonempty`,
  `PaperLib.CoxeterSystem.IsCoxeterMatroid.isMinimalCosetRep`,
  `PaperLib.CoxeterSystem.IsCoxeterMatroid.exists_max`,
  `PaperLib.CoxeterSystem.isCoxeterMatroid_iff_existsUnique_max`,
  `PaperLib.CoxeterSystem.isCoxeterMatroid_singleton`,
  `PaperLib.CoxeterSystem.isCoxeterMatroid_pair_mul_simple`, and
  `PaperLib.CoxeterSystem.isCoxeterMatroid_iff_min` (equivalence with unique Bruhat minimum when
  `cs` admits a longest element `cs.IsLongest w₀`).
- `PaperLib.CoxeterSystem.IsMinimalCosetRep.mono`,
  `PaperLib.CoxeterSystem.minimalCosetRep_minimalCosetRep_of_subset`,
  `PaperLib.CoxeterSystem.minimalCosetRep_mul_minimalCosetRep_of_subset`, and
  `PaperLib.CoxeterSystem.IsCoxeterMatroid.image_minimalCosetRep`: shift / projection of a Coxeter
  matroid to a coarser parabolic quotient `J ⊆ I`.
- `PaperLib.CoxeterSystem.underlyingFlagMatroid_def`,
  `PaperLib.CoxeterSystem.mem_underlyingFlagMatroid_iff`,
  `PaperLib.CoxeterSystem.IsCoxeterMatroid.underlyingFlagMatroid`,
  `PaperLib.CoxeterSystem.isCoxeterMatroid_of_underlyingFlagMatroid`,
  `PaperLib.CoxeterSystem.isCoxeterMatroid_iff_underlyingFlagMatroid`, and
  `PaperLib.CoxeterSystem.isCoxeterMatroid_iff_image_underlyingFlagMatroid`: lifting between
  parabolic quotients and underlying flag matroids (`J = ∅`) via the longest element of
  `cs.parabolic J`.

## References

- I. M. Gel'fand and V. V. Serganova, *Combinatorial geometries and torus strata on homogeneous
  compact manifolds*, Russian Mathematical Surveys 42 (1987), no. 2, 133–168,
  `doi:10.1070/rm1987v042n02abeh001308`.
- V. V. Deodhar, *Some characterizations of Bruhat ordering on a Coxeter group and determination
  of the relative Möbius function*, Inventiones Mathematicae 39 (1977), 187–198,
  `doi:10.1007/bf01390109`.
- A. V. Borovik, I. M. Gel'fand, and N. White, *Coxeter Matroids*, Progress in Mathematics 216,
  Birkhäuser, 2003, `doi:10.1007/978-1-4612-2066-4`.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer, 2005, `doi:10.1007/3-540-27596-7`.
-/

public section

namespace PaperLib.CoxeterSystem

section GeneralCoxeterMatroid

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : _root_.CoxeterSystem M W)

/-- A nonempty subset `X : Set W` of minimal left-coset representatives modulo `cs.parabolic J`
is a **Coxeter matroid** (`IsCoxeterMatroid cs J X`) if for every twist `w : W` there exists an
element `m ∈ X` whose shifted coset representative `cs.minimalCosetRep J (w * m)` dominates
`cs.minimalCosetRep J (w * x)` in strong Bruhat order for all `x ∈ X`. -/
def IsCoxeterMatroid (J : Set B) (X : Set W) : Prop :=
  X.Nonempty ∧ (∀ x ∈ X, cs.IsMinimalCosetRep J x) ∧
    ∀ w : W, ∃ m ∈ X, ∀ x ∈ X,
      cs.BruhatLE (cs.minimalCosetRep J (w * x)) (cs.minimalCosetRep J (w * m))

/-- Definitional unfolding of `PaperLib.CoxeterSystem.IsCoxeterMatroid`. -/
theorem isCoxeterMatroid_def (J : Set B) (X : Set W) :
    IsCoxeterMatroid cs J X =
      (X.Nonempty ∧ (∀ x ∈ X, cs.IsMinimalCosetRep J x) ∧
        ∀ w : W, ∃ m ∈ X, ∀ x ∈ X,
          cs.BruhatLE (cs.minimalCosetRep J (w * x)) (cs.minimalCosetRep J (w * m))) := (rfl)

/-- Equivalence unfolding of `PaperLib.CoxeterSystem.IsCoxeterMatroid`. -/
theorem isCoxeterMatroid_iff {J : Set B} {X : Set W} :
    IsCoxeterMatroid cs J X ↔
      X.Nonempty ∧ (∀ x ∈ X, cs.IsMinimalCosetRep J x) ∧
        ∀ w : W, ∃ m ∈ X, ∀ x ∈ X,
          cs.BruhatLE (cs.minimalCosetRep J (w * x)) (cs.minimalCosetRep J (w * m)) := Iff.rfl

section DotAndBasic

variable {cs} {J : Set B} {X : Set W}

/-- A Coxeter matroid is nonempty. -/
theorem IsCoxeterMatroid.nonempty (hX : IsCoxeterMatroid cs J X) : X.Nonempty := hX.1

/-- Every element of a Coxeter matroid modulo `J` is a minimal coset representative for `J`. -/
theorem IsCoxeterMatroid.isMinimalCosetRep (hX : IsCoxeterMatroid cs J X) {x : W} (hx : x ∈ X) :
    cs.IsMinimalCosetRep J x := hX.2.1 x hx

/-- For every twist `w : W`, a Coxeter matroid `X` contains a `w`-Bruhat maximum after projecting
onto `W^J`. -/
theorem IsCoxeterMatroid.exists_max (hX : IsCoxeterMatroid cs J X) (w : W) :
    ∃ m ∈ X, ∀ x ∈ X,
      cs.BruhatLE (cs.minimalCosetRep J (w * x)) (cs.minimalCosetRep J (w * m)) := hX.2.2 w

end DotAndBasic

/-- A subset `X : Set W` of `W^J` is a Coxeter matroid if and only if it is nonempty, lies in
`W^J`, and for every `w : W` the projected shifted set `cs.minimalCosetRep J '' ((w * ·) '' X)`
has a unique Bruhat maximum. -/
theorem isCoxeterMatroid_iff_existsUnique_max {J : Set B} {X : Set W} :
    IsCoxeterMatroid cs J X ↔
      X.Nonempty ∧ (∀ x ∈ X, cs.IsMinimalCosetRep J x) ∧
        ∀ w : W, ∃! y, y ∈ cs.minimalCosetRep J '' ((w * ·) '' X) ∧
          ∀ z ∈ cs.minimalCosetRep J '' ((w * ·) '' X), cs.BruhatLE z y := by
  constructor
  · rintro ⟨hne, hmin, hmax⟩
    refine ⟨hne, hmin, fun w ↦ ?_⟩
    obtain ⟨m, hmX, hm⟩ := hmax w
    refine ⟨cs.minimalCosetRep J (w * m), ⟨⟨w * m, ⟨m, hmX, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · rintro z ⟨_, ⟨x, hxX, rfl⟩, rfl⟩
      exact hm x hxX
    · rintro y ⟨⟨_, ⟨x, hxX, rfl⟩, rfl⟩, hy⟩
      exact (hm x hxX).antisymm (hy _ ⟨w * m, ⟨m, hmX, rfl⟩, rfl⟩)
  · rintro ⟨hne, hmin, huniq⟩
    refine ⟨hne, hmin, fun w ↦ ?_⟩
    obtain ⟨y, ⟨⟨_, ⟨m, hmX, rfl⟩, rfl⟩, hy⟩, _⟩ := huniq w
    exact ⟨m, hmX, fun x hxX ↦ hy _ ⟨w * x, ⟨x, hxX, rfl⟩, rfl⟩⟩

private theorem isMinimalCosetRep_empty_local (w : W) : cs.IsMinimalCosetRep ∅ w :=
  cs.isMinimalCosetRep_iff.mpr (by simp)

private theorem minimalCosetRep_empty_local (w : W) : cs.minimalCosetRep ∅ w = w :=
  ((cs.eq_minimalCosetRep_iff).mpr
    ⟨isMinimalCosetRep_empty_local cs w, by
      rw [cs.parabolic_empty, inv_mul_cancel]
      exact Subgroup.one_mem _⟩).symm

private theorem bruhatLE_mul_parabolic_of_forall_isRightDescent {J : Set B} {a b : W}
    (hab : cs.BruhatLE a b) (hb : ∀ j ∈ J, cs.IsRightDescent b j)
    {u : W} (hu : u ∈ cs.parabolic J) : cs.BruhatLE (a * u) b := by
  obtain ⟨ω, hωJ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
  induction ω generalizing a with
  | nil => simpa only [cs.wordProd_nil, mul_one] using hab
  | cons j ω ih =>
    rw [cs.wordProd_cons, ← mul_assoc]
    exact ih (hab.mul_simple_of_isRightDescent j (hb j (hωJ j List.mem_cons_self)))
      (fun i hi ↦ hωJ i (List.mem_cons_of_mem j hi))
      (cs.wordProd_mem_parabolic fun i hi ↦ hωJ i (List.mem_cons_of_mem j hi))

private theorem bruhatLE_minimalCosetRep_left_mul_w0_iff {w₀ : W} (hw₀ : cs.IsLongest w₀)
    {J : Set B} (a b : W) :
    cs.BruhatLE (cs.minimalCosetRep J a) (cs.minimalCosetRep J b) ↔
      cs.BruhatLE (cs.minimalCosetRep J (w₀ * b)) (cs.minimalCosetRep J (w₀ * a)) := by
  have hmax : ∀ z u : W, u ∈ cs.parabolic J →
      cs.BruhatLE (z * u) (w₀ * cs.minimalCosetRep J (w₀ * z)) := by
    intro z u hu
    rw [← hw₀.bruhatLE_mul_left_iff, hw₀.mul_mul_cancel_left]
    have hmem : (w₀ * z)⁻¹ * (w₀ * (z * u)) ∈ cs.parabolic J := by
      rw [mul_inv_rev, hw₀.inv_eq, mul_assoc z⁻¹ w₀ (w₀ * (z * u)),
        hw₀.mul_mul_cancel_left, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hu
    rw [show w₀ * (z * u) = cs.minimalCosetRep J (w₀ * z) *
        ((cs.minimalCosetRep J (w₀ * z))⁻¹ * (w₀ * z) *
          ((w₀ * z)⁻¹ * (w₀ * (z * u)))) by
      rw [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left]]
    refine (cs.isMinimalCosetRep_minimalCosetRep J (w₀ * z)).bruhatLE_mul cs ?_
    exact mul_mem (by simpa using inv_mem (cs.inv_mul_minimalCosetRep_mem J (w₀ * z))) hmem
  have hisRightDesc : ∀ z : W, ∀ j ∈ J,
      cs.IsRightDescent (w₀ * cs.minimalCosetRep J (w₀ * z)) j := by
    intro z j hj
    have hmem_z : z⁻¹ * (w₀ * cs.minimalCosetRep J (w₀ * z)) ∈ cs.parabolic J := by
      have h := cs.inv_mul_minimalCosetRep_mem J (w₀ * z)
      rwa [mul_inv_rev, hw₀.inv_eq, mul_assoc] at h
    have hle := hmax z (z⁻¹ * (w₀ * cs.minimalCosetRep J (w₀ * z)) * cs.simple j)
      (mul_mem hmem_z (cs.simple_mem_parabolic hj))
    rw [← mul_assoc z (z⁻¹ * _), mul_inv_cancel_left] at hle
    have hne : cs.length (w₀ * cs.minimalCosetRep J (w₀ * z) * cs.simple j) ≠
        cs.length (w₀ * cs.minimalCosetRep J (w₀ * z)) := by
      have hne_inv := (cs.isReflection_simple j).length_mul_right_ne
        (w₀ * cs.minimalCosetRep J (w₀ * z))⁻¹
      have hL : cs.length (cs.simple j * (w₀ * cs.minimalCosetRep J (w₀ * z))⁻¹) =
          cs.length (w₀ * cs.minimalCosetRep J (w₀ * z) * cs.simple j) := by
        rw [← cs.length_inv, mul_inv_rev, cs.inv_simple, inv_inv]
      have hR : cs.length (w₀ * cs.minimalCosetRep J (w₀ * z))⁻¹ =
          cs.length (w₀ * cs.minimalCosetRep J (w₀ * z)) := cs.length_inv _
      rwa [hL, hR] at hne_inv
    have hlt := lt_of_le_of_ne hle.length_le hne
    rw [cs.isRightDescent_iff]
    have := cs.length_mul_simple (w₀ * cs.minimalCosetRep J (w₀ * z)) j
    omega
  constructor
  · intro hab
    have hma_mem : (cs.minimalCosetRep J a)⁻¹ * (w₀ * cs.minimalCosetRep J (w₀ * a)) ∈
        cs.parabolic J := by
      have ha1 := cs.inv_mul_minimalCosetRep_mem J a
      have ha2 := cs.inv_mul_minimalCosetRep_mem J (w₀ * a)
      rw [mul_inv_rev, hw₀.inv_eq, mul_assoc] at ha2
      simpa [mul_assoc] using mul_mem (inv_mem ha1) ha2
    have h1 := bruhatLE_mul_parabolic_of_forall_isRightDescent cs
      (hab.trans (by
        have hb1 := cs.inv_mul_minimalCosetRep_mem J b
        have hb2 := cs.inv_mul_minimalCosetRep_mem J (w₀ * b)
        rw [mul_inv_rev, hw₀.inv_eq, mul_assoc] at hb2
        have hb_eq : w₀ * cs.minimalCosetRep J (w₀ * b) =
            cs.minimalCosetRep J b *
              ((cs.minimalCosetRep J b)⁻¹ * b *
                (b⁻¹ * (w₀ * cs.minimalCosetRep J (w₀ * b)))) := by
          rw [mul_assoc _ _ (b⁻¹ * _), mul_inv_cancel_left, mul_inv_cancel_left]
        rw [hb_eq]
        exact (cs.isMinimalCosetRep_minimalCosetRep J b).bruhatLE_mul cs
          (mul_mem (by simpa using inv_mem hb1) hb2)))
      (hisRightDesc b) hma_mem
    rw [mul_inv_cancel_left] at h1
    rwa [← hw₀.bruhatLE_mul_left_iff]
  · intro hba
    have hw0_inv := hba
    rw [← hw₀.bruhatLE_mul_left_iff] at hw0_inv
    have hma_le : cs.BruhatLE (cs.minimalCosetRep J a)
        (w₀ * cs.minimalCosetRep J (w₀ * a)) := by
      have ha_mem : (cs.minimalCosetRep J a)⁻¹ * (w₀ * cs.minimalCosetRep J (w₀ * a)) ∈
          cs.parabolic J := by
        have ha1 := cs.inv_mul_minimalCosetRep_mem J a
        have ha2 := cs.inv_mul_minimalCosetRep_mem J (w₀ * a)
        rw [mul_inv_rev, hw₀.inv_eq, mul_assoc] at ha2
        simpa [mul_assoc] using mul_mem (inv_mem ha1) ha2
      rw [← mul_inv_cancel_left (cs.minimalCosetRep J a) (w₀ * cs.minimalCosetRep J (w₀ * a))]
      exact (cs.isMinimalCosetRep_minimalCosetRep J a).bruhatLE_mul cs ha_mem
    have h1 := hma_le.trans hw0_inv
    have hb_mem : (w₀ * cs.minimalCosetRep J (w₀ * b))⁻¹ * cs.minimalCosetRep J b ∈
        cs.parabolic J := by
      have hb1 := cs.inv_mul_minimalCosetRep_mem J b
      have hb2 := cs.inv_mul_minimalCosetRep_mem J (w₀ * b)
      rw [mul_inv_rev, hw₀.inv_eq, mul_assoc] at hb2
      simpa [mul_assoc] using mul_mem (inv_mem hb2) hb1
    exact (cs.isMinimalCosetRep_minimalCosetRep J a).bruhatLE_of_bruhatLE_mul cs
      (by simpa using inv_mem hb_mem)
      (by rwa [mul_inv_cancel_left])

/-- When `cs` admits a longest element `w₀`, `X` is a Coxeter matroid if and only if it is nonempty,
lies in `W^J`, and for every `w : W` the shifted coset projection admits a unique Bruhat minimum. -/
theorem isCoxeterMatroid_iff_min {w₀ : W} (hw₀ : cs.IsLongest w₀) {J : Set B} {X : Set W} :
    IsCoxeterMatroid cs J X ↔
      X.Nonempty ∧ (∀ x ∈ X, cs.IsMinimalCosetRep J x) ∧
        ∀ w : W, ∃ m ∈ X, ∀ x ∈ X,
          cs.BruhatLE (cs.minimalCosetRep J (w * m)) (cs.minimalCosetRep J (w * x)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h w
    obtain ⟨m, hmX, hm⟩ := h (w₀ * w)
    refine ⟨m, hmX, fun x hxX ↦ ?_⟩
    have hmx := hm x hxX
    rw [mul_assoc, mul_assoc] at hmx
    exact (bruhatLE_minimalCosetRep_left_mul_w0_iff cs hw₀ (w * m) (w * x)).mpr hmx
  · intro h w
    obtain ⟨m, hmX, hm⟩ := h (w₀ * w)
    refine ⟨m, hmX, fun x hxX ↦ ?_⟩
    have hmx := hm x hxX
    rw [mul_assoc, mul_assoc] at hmx
    exact (bruhatLE_minimalCosetRep_left_mul_w0_iff cs hw₀ (w * x) (w * m)).mpr hmx

/-- Every singleton `{u}` of a minimal coset representative `u ∈ W^J` is a Coxeter matroid. -/
theorem isCoxeterMatroid_singleton {J : Set B} {u : W} (hu : cs.IsMinimalCosetRep J u) :
    IsCoxeterMatroid cs J {u} :=
  ⟨Set.singleton_nonempty u, fun _ hx ↦ hx ▸ hu, fun _ ↦ ⟨u, rfl, fun _ hx ↦
    hx ▸ cs.bruhatLE_refl _⟩⟩

/-- Any pair `{u, u * cs.simple i}` of minimal coset representatives modulo `J` differing by right
multiplication by a simple reflection is a Coxeter matroid modulo `J`. -/
theorem isCoxeterMatroid_pair_mul_simple {J : Set B} {u : W} {i : B}
    (hu : cs.IsMinimalCosetRep J u) (hus : cs.IsMinimalCosetRep J (u * cs.simple i)) :
    IsCoxeterMatroid cs J {u, u * cs.simple i} := by
  refine ⟨Set.insert_nonempty u _, ?_, fun w ↦ ?_⟩
  · rintro x (rfl | rfl)
    · exact hu
    · exact hus
  · by_cases hdesc : cs.IsRightDescent (w * u) i
    · refine ⟨u, Or.inl rfl, ?_⟩
      rintro x (rfl | rfl)
      · exact cs.bruhatLE_refl _
      · rw [← mul_assoc]
        exact ((cs.bruhatLE_refl (w * u)).mul_simple_of_isRightDescent i hdesc).minimalCosetRep J
    · refine ⟨u * cs.simple i, Or.inr rfl, ?_⟩
      rintro x (rfl | hux)
      · rw [← mul_assoc]
        exact ((cs.bruhatLE_refl (w * x)).bruhatLE_mul_simple hdesc).minimalCosetRep J
      · exact hux ▸ cs.bruhatLE_refl _

section ShiftAndFlagMatroid

/-- Monotonicity of `IsMinimalCosetRep` downward along index-set inclusion: if `J ⊆ I`, then
every minimal coset representative for `I` is a minimal coset representative for `J`. -/
theorem IsMinimalCosetRep.mono {J I : Set B} (hJI : J ⊆ I) {u : W}
    (hu : cs.IsMinimalCosetRep I u) : cs.IsMinimalCosetRep J u :=
  cs.isMinimalCosetRep_iff.mpr fun j hj ↦ cs.isMinimalCosetRep_iff.mp hu j (hJI hj)

/-- Nested parabolic coset projection: for `J ⊆ I`, projecting first to `W^J` and then to `W^I`
equals projecting directly to `W^I`. -/
theorem minimalCosetRep_minimalCosetRep_of_subset {J I : Set B} (hJI : J ⊆ I) (w : W) :
    cs.minimalCosetRep I (cs.minimalCosetRep J w) = cs.minimalCosetRep I w := by
  refine cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr ?_
  simpa using cs.parabolic_mono hJI (inv_mem (cs.inv_mul_minimalCosetRep_mem J w))

/-- Left multiplication preserves `minimalCosetRep` modulo right coset reduction:
`cs.minimalCosetRep I (w * cs.minimalCosetRep J x) = cs.minimalCosetRep I (w * x)` when
`J ⊆ I`. -/
theorem minimalCosetRep_mul_minimalCosetRep_of_subset {J I : Set B} (hJI : J ⊆ I) (w x : W) :
    cs.minimalCosetRep I (w * cs.minimalCosetRep J x) = cs.minimalCosetRep I (w * x) := by
  refine cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr ?_
  have hmem : (w * cs.minimalCosetRep J x)⁻¹ * (w * x) =
      (x⁻¹ * cs.minimalCosetRep J x)⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc (cs.minimalCosetRep J x)⁻¹ w⁻¹ (w * x),
      ← mul_assoc w⁻¹ w x, inv_mul_cancel, one_mul]
  rw [hmem]
  exact cs.parabolic_mono hJI (inv_mem (cs.inv_mul_minimalCosetRep_mem J x))

/-- **Projection / shift of a Coxeter matroid** (Borovik–Gel'fand–White): if `X` is a Coxeter
matroid modulo `J` and `J ⊆ I`, then `cs.minimalCosetRep I '' X` is a Coxeter matroid modulo `I`. -/
theorem IsCoxeterMatroid.image_minimalCosetRep {cs : _root_.CoxeterSystem M W} {J I : Set B}
    {X : Set W} (hX : IsCoxeterMatroid cs J X) (hJI : J ⊆ I) :
    IsCoxeterMatroid cs I (cs.minimalCosetRep I '' X) := by
  refine ⟨hX.nonempty.image _, ?_, fun w ↦ ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact cs.isMinimalCosetRep_minimalCosetRep I x
  · obtain ⟨m, hmX, hm⟩ := hX.exists_max w
    refine ⟨cs.minimalCosetRep I m, ⟨m, hmX, rfl⟩, ?_⟩
    rintro _ ⟨x, hxX, rfl⟩
    rw [minimalCosetRep_mul_minimalCosetRep_of_subset cs le_rfl w x,
      minimalCosetRep_mul_minimalCosetRep_of_subset cs le_rfl w m,
      ← minimalCosetRep_minimalCosetRep_of_subset cs hJI (w * x),
      ← minimalCosetRep_minimalCosetRep_of_subset cs hJI (w * m)]
    exact (hm x hxX).minimalCosetRep I

/-- The **underlying flag matroid** (or parabolic lift to `W = W^∅`) of `X : Set W` modulo `J`:
the union `⋃ x ∈ X, x · W_J` of all left cosets of `cs.parabolic J` represented in `X`. -/
def underlyingFlagMatroid (J : Set B) (X : Set W) : Set W :=
  {y : W | ∃ x ∈ X, ∃ u ∈ cs.parabolic J, y = x * u}

/-- Definitional unfolding of `PaperLib.CoxeterSystem.underlyingFlagMatroid`. -/
theorem underlyingFlagMatroid_def (J : Set B) (X : Set W) :
    underlyingFlagMatroid cs J X = {y : W | ∃ x ∈ X, ∃ u ∈ cs.parabolic J, y = x * u} := (rfl)

/-- Membership characterization of `PaperLib.CoxeterSystem.underlyingFlagMatroid`. -/
@[grind =]
theorem mem_underlyingFlagMatroid_iff {J : Set B} {X : Set W} {y : W} :
    y ∈ underlyingFlagMatroid cs J X ↔ ∃ x ∈ X, ∃ u ∈ cs.parabolic J, y = x * u := Iff.rfl

private theorem isRightDescent_mul_parabolic_longestElement {J : Set B} [Finite (cs.parabolic J)]
    {b : W} (hb : cs.IsMinimalCosetRep J b) {j : B} (hj : j ∈ J) :
    cs.IsRightDescent (b * ((cs.parabolicSystem J).longestElement : W)) j := by
  set w₀J : cs.parabolic J := (cs.parabolicSystem J).longestElement
  have hdesc_sub : (cs.parabolicSystem J).IsRightDescent w₀J ⟨j, hj⟩ :=
    (cs.parabolicSystem J).isLongest_longestElement.isRightDescent ⟨j, hj⟩
  have hlen1 := cs.length_mul_of_isMinimalCosetRep hb w₀J.2
  have hlen2 := cs.length_mul_of_isMinimalCosetRep hb
    (mul_mem w₀J.2 (cs.simple_mem_parabolic hj))
  have hlen_sub : cs.length (w₀J.1 * cs.simple j) + 1 = cs.length w₀J.1 := by
    have h := (cs.parabolicSystem J).isRightDescent_iff.mp hdesc_sub
    simpa [cs.parabolicSystem_length, cs.parabolicSystem_simple] using h
  rw [cs.isRightDescent_iff, mul_assoc, hlen1, hlen2]
  omega

/-- **Lifting a Coxeter matroid to its underlying flag matroid**: if `X` is a Coxeter matroid
modulo `J` and `cs.parabolic J` is finite, then `underlyingFlagMatroid cs J X` is a Coxeter matroid
in `W = W^∅`. -/
theorem IsCoxeterMatroid.underlyingFlagMatroid {cs : _root_.CoxeterSystem M W} {J : Set B}
    [Finite (cs.parabolic J)] {X : Set W} (hX : IsCoxeterMatroid cs J X) :
    IsCoxeterMatroid cs ∅ (underlyingFlagMatroid cs J X) := by
  refine ⟨?_, fun y _ ↦ isMinimalCosetRep_empty_local cs y, fun w ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hX.nonempty
    exact ⟨x, x, hx, 1, one_mem _, (mul_one x).symm⟩
  · obtain ⟨m, hmX, hm⟩ := hX.exists_max w
    set w₀J : W := ((cs.parabolicSystem J).longestElement : W)
    have hw₀J_mem : w₀J ∈ cs.parabolic J := (cs.parabolicSystem J).longestElement.2
    have hproj_mem : (w * m)⁻¹ * cs.minimalCosetRep J (w * m) ∈ cs.parabolic J :=
      cs.inv_mul_minimalCosetRep_mem J (w * m)
    let u₀ : W := (w * m)⁻¹ * cs.minimalCosetRep J (w * m) * w₀J
    have hu₀ : u₀ ∈ cs.parabolic J := mul_mem hproj_mem hw₀J_mem
    refine ⟨m * u₀, ⟨m, hmX, u₀, hu₀, rfl⟩, ?_⟩
    rintro y ⟨x, hxX, u, huJ, rfl⟩
    simp only [minimalCosetRep_empty_local]
    have hm_top : w * (m * u₀) = cs.minimalCosetRep J (w * m) * w₀J := by
      dsimp [u₀]
      rw [← mul_assoc w m _, ← mul_assoc (w * m) ((w * m)⁻¹ * cs.minimalCosetRep J (w * m)) w₀J,
        mul_inv_cancel_left]
    rw [hm_top]
    have hx_le : cs.BruhatLE (cs.minimalCosetRep J (w * x)) (cs.minimalCosetRep J (w * m)) :=
      hm x hxX
    have hx_top : cs.BruhatLE (cs.minimalCosetRep J (w * x))
        (cs.minimalCosetRep J (w * m) * w₀J) :=
      hx_le.trans ((cs.isMinimalCosetRep_minimalCosetRep J (w * m)).bruhatLE_mul cs hw₀J_mem)
    have hv : (cs.minimalCosetRep J (w * x))⁻¹ * (w * (x * u)) ∈ cs.parabolic J := by
      rw [← mul_assoc w x u, ← mul_assoc (cs.minimalCosetRep J (w * x))⁻¹ (w * x) u]
      exact mul_mem (by simpa using inv_mem (cs.inv_mul_minimalCosetRep_mem J (w * x))) huJ
    rw [show w * (x * u) = cs.minimalCosetRep J (w * x) *
        ((cs.minimalCosetRep J (w * x))⁻¹ * (w * (x * u))) by rw [mul_inv_cancel_left]]
    exact bruhatLE_mul_parabolic_of_forall_isRightDescent cs hx_top
      (fun j hj ↦ isRightDescent_mul_parabolic_longestElement cs
        (cs.isMinimalCosetRep_minimalCosetRep J (w * m)) hj)
      hv

/-- Conversely, if every element of `X` is a minimal coset representative modulo `J` and the
underlying flag matroid `underlyingFlagMatroid cs J X` is a Coxeter matroid modulo `∅`, then `X` is
a Coxeter matroid modulo `J`. -/
theorem isCoxeterMatroid_of_underlyingFlagMatroid {J : Set B} {X : Set W}
    (hmin : ∀ x ∈ X, cs.IsMinimalCosetRep J x)
    (hflag : IsCoxeterMatroid cs ∅ (underlyingFlagMatroid cs J X)) :
    IsCoxeterMatroid cs J X := by
  refine ⟨?_, hmin, fun w ↦ ?_⟩
  · obtain ⟨_, x, hxX, _, -, rfl⟩ := hflag.nonempty
    exact ⟨x, hxX⟩
  · obtain ⟨m', ⟨m, hmX, u, huJ, rfl⟩, hm'⟩ := hflag.exists_max w
    refine ⟨m, hmX, fun x hxX ↦ ?_⟩
    have hx_le := hm' x ⟨x, hxX, 1, one_mem _, (mul_one x).symm⟩
    simp only [minimalCosetRep_empty_local] at hx_le
    have hproj := hx_le.minimalCosetRep J
    have hmul : cs.minimalCosetRep J (w * (m * u)) = cs.minimalCosetRep J (w * m) := by
      refine cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr ?_
      rw [mul_inv_rev, mul_inv_rev, mul_assoc]
      simpa [mul_assoc] using inv_mem huJ
    rwa [hmul] at hproj

/-- **Characterization via the underlying flag matroid**: when `cs.parabolic J` is finite and
`X ⊆ W^J`, `X` is a Coxeter matroid modulo `J` if and only if `underlyingFlagMatroid cs J X` is a
Coxeter matroid modulo `∅`. -/
theorem isCoxeterMatroid_iff_underlyingFlagMatroid {J : Set B} [Finite (cs.parabolic J)]
    {X : Set W} (hmin : ∀ x ∈ X, cs.IsMinimalCosetRep J x) :
    IsCoxeterMatroid cs J X ↔ IsCoxeterMatroid cs ∅ (underlyingFlagMatroid cs J X) :=
  ⟨fun h ↦ h.underlyingFlagMatroid, fun h ↦ isCoxeterMatroid_of_underlyingFlagMatroid cs hmin h⟩

/-- **Intermediate parabolic characterization**: for `J ⊆ I` with `cs.parabolic I` finite and
`X ⊆ W^I`, `X` is a Coxeter matroid modulo `I` if and only if its projection
`cs.minimalCosetRep J '' underlyingFlagMatroid cs I X` onto `W^J` is a Coxeter matroid modulo
`J`. -/
theorem isCoxeterMatroid_iff_image_underlyingFlagMatroid {J I : Set B} (hJI : J ⊆ I)
    [Finite (cs.parabolic I)] {X : Set W} (hmin : ∀ x ∈ X, cs.IsMinimalCosetRep I x) :
    IsCoxeterMatroid cs I X ↔
      IsCoxeterMatroid cs J (cs.minimalCosetRep J '' underlyingFlagMatroid cs I X) := by
  constructor
  · intro hX
    exact hX.underlyingFlagMatroid.image_minimalCosetRep (Set.empty_subset J)
  · intro hJ
    have hJ' := hJ.image_minimalCosetRep hJI
    have himg_eq :
        cs.minimalCosetRep I '' (cs.minimalCosetRep J '' underlyingFlagMatroid cs I X) = X := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, ⟨x, hxX, u, huI, rfl⟩, rfl⟩, rfl⟩
        rw [minimalCosetRep_minimalCosetRep_of_subset cs hJI (x * u)]
        have hmx : cs.minimalCosetRep I (x * u) = x :=
          ((cs.eq_minimalCosetRep_iff).mpr
            ⟨hmin x hxX, by simpa [mul_assoc] using inv_mem huI⟩).symm
        rwa [hmx]
      · intro hz
        refine ⟨cs.minimalCosetRep J z, ⟨z, ⟨z, hz, 1, one_mem _, (mul_one z).symm⟩, rfl⟩, ?_⟩
        rw [minimalCosetRep_minimalCosetRep_of_subset cs hJI z]
        exact (hmin z hz).minimalCosetRep_eq cs
    rwa [himg_eq] at hJ'

end ShiftAndFlagMatroid

end GeneralCoxeterMatroid

end PaperLib.CoxeterSystem

namespace PaperLib.Equiv.Perm

open TauCeti
open PaperLib.CoxeterSystem

private theorem simple_fin4_eq_swap (i : Fin 3) :
    (permCoxeterSystem 4).simple i =
      _root_.Equiv.swap (⟨i.val, by omega⟩ : Fin 4) ⟨i.val + 1, by omega⟩ := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
  have hs1 : BraidGroup.strand (n := 4) i = ⟨i.val, by omega⟩ :=
    Fin.ext (BraidGroup.val_strand (n := 4) i)
  have hs2 : BraidGroup.strandSucc (n := 4) i = ⟨i.val + 1, by omega⟩ :=
    Fin.ext (BraidGroup.val_strandSucc (n := 4) i)
  rw [hs1, hs2]

private theorem isMinimalCosetRep_fin4_pair (σ : _root_.Equiv.Perm (Fin 4))
    (h0 : σ 0 < σ 1) (h2 : σ 2 < σ 3) :
    (permCoxeterSystem 4).IsMinimalCosetRep ({(0 : Fin 3), 2} : Set (Fin 3)) σ := by
  rw [(permCoxeterSystem 4).isMinimalCosetRep_iff]
  rintro j (rfl | rfl)
  · rw [isRightDescent_permCoxeterSystem_iff]
    have hs1 : BraidGroup.strand (n := 4) (0 : Fin 3) = 0 :=
      Fin.ext (BraidGroup.val_strand (n := 4) (0 : Fin 3))
    have hs2 : BraidGroup.strandSucc (n := 4) (0 : Fin 3) = 1 :=
      Fin.ext (BraidGroup.val_strandSucc (n := 4) (0 : Fin 3))
    rw [hs1, hs2]
    exact h0.not_gt
  · rw [isRightDescent_permCoxeterSystem_iff]
    have hs1 : BraidGroup.strand (n := 4) (2 : Fin 3) = 2 :=
      Fin.ext (BraidGroup.val_strand (n := 4) (2 : Fin 3))
    have hs2 : BraidGroup.strandSucc (n := 4) (2 : Fin 3) = 3 :=
      Fin.ext (BraidGroup.val_strandSucc (n := 4) (2 : Fin 3))
    rw [hs1, hs2]
    exact h2.not_gt

private theorem isCoxeterMatroid_fin4_witness :
    (1 : _root_.Equiv.Perm (Fin 4)) ≠ _root_.Equiv.swap (1 : Fin 4) 2 ∧
      IsCoxeterMatroid (permCoxeterSystem 4) ({(0 : Fin 3), 2} : Set (Fin 3))
        {1, _root_.Equiv.swap (1 : Fin 4) 2} := by
  refine ⟨by decide, ?_⟩
  have hs1 : (1 : _root_.Equiv.Perm (Fin 4)) * (permCoxeterSystem 4).simple (1 : Fin 3) =
      _root_.Equiv.swap (1 : Fin 4) 2 := by
    rw [one_mul, simple_fin4_eq_swap]
    rfl
  rw [← hs1]
  refine isCoxeterMatroid_pair_mul_simple (permCoxeterSystem 4)
    (isMinimalCosetRep_fin4_pair 1 (by decide) (by decide)) ?_
  rw [hs1]
  exact isMinimalCosetRep_fin4_pair _ (by decide) (by decide)

private theorem not_isCoxeterMatroid_fin4_witness :
    let J : Set (Fin 3) := {(0 : Fin 3), 2}
    let u : _root_.Equiv.Perm (Fin 4) :=
      _root_.Equiv.swap (0 : Fin 4) 2 * _root_.Equiv.swap (1 : Fin 4) 3
    (∀ x ∈ ({1, u} : Set (_root_.Equiv.Perm (Fin 4))),
      (permCoxeterSystem 4).IsMinimalCosetRep J x) ∧
      ¬ IsCoxeterMatroid (permCoxeterSystem 4) J {1, u} := by
  intro J u
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro x (rfl | rfl)
    · exact isMinimalCosetRep_fin4_pair 1 (by decide) (by decide)
    · exact isMinimalCosetRep_fin4_pair u (by decide) (by decide)
  · let w : _root_.Equiv.Perm (Fin 4) := _root_.Equiv.swap (1 : Fin 4) 3
    let a : _root_.Equiv.Perm (Fin 4) :=
      _root_.Equiv.swap (2 : Fin 4) 3 * _root_.Equiv.swap (1 : Fin 4) 2
    let b : _root_.Equiv.Perm (Fin 4) :=
      _root_.Equiv.swap (0 : Fin 4) 1 * _root_.Equiv.swap (1 : Fin 4) 2
    have ha_eq : (permCoxeterSystem 4).minimalCosetRep J (w * 1) = a := by
      refine ((permCoxeterSystem 4).eq_minimalCosetRep_iff.mpr
        ⟨isMinimalCosetRep_fin4_pair a (by decide) (by decide), ?_⟩).symm
      have hprod : (w * 1)⁻¹ * a = (permCoxeterSystem 4).simple (2 : Fin 3) := by
        rw [simple_fin4_eq_swap]; ext i; fin_cases i <;> decide
      rw [hprod]
      exact (permCoxeterSystem 4).simple_mem_parabolic (Or.inr rfl)
    have hb_eq : (permCoxeterSystem 4).minimalCosetRep J (w * u) = b := by
      refine ((permCoxeterSystem 4).eq_minimalCosetRep_iff.mpr
        ⟨isMinimalCosetRep_fin4_pair b (by decide) (by decide), ?_⟩).symm
      have hprod : (w * u)⁻¹ * b = (permCoxeterSystem 4).simple (0 : Fin 3) := by
        rw [simple_fin4_eq_swap]; ext i; fin_cases i <;> decide
      rw [hprod]
      exact (permCoxeterSystem 4).simple_mem_parabolic (Or.inl rfl)
    have hlen_a : (permCoxeterSystem 4).length a = 2 := by
      rw [permCoxeterSystem_length_eq_card_inversion]; decide
    have hlen_b : (permCoxeterSystem 4).length b = 2 := by
      rw [permCoxeterSystem_length_eq_card_inversion]; decide
    have hab : a ≠ b := by decide
    obtain ⟨m, hmX, hm⟩ := hX.exists_max w
    rcases hmX with rfl | rfl
    · have hle := hm u (Or.inr rfl)
      rw [ha_eq, hb_eq] at hle
      have hlt := hle.length_lt_of_ne hab.symm
      omega
    · have hle := hm 1 (Or.inl rfl)
      rw [ha_eq, hb_eq] at hle
      have hlt := hle.length_lt_of_ne hab
      omega

end PaperLib.Equiv.Perm
