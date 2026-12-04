module

public import PaperLib.Algebra.ClusterScattering.RealRootPattern

/-!
# Sign-Coherence Hierarchies, Acyclic Real-Root Consequences, and Rank-Four Obstructions

This module synthesizes the tropical, principal framed, quasi-Cartan companion, and Kac–Moody
real-root layers into a unified hierarchy of sign-coherence and real-root properties parameterized
by a finite index set $I$, together with unconditional rank-$\le 2$ validity and Seven's rank-$4$
imaginary-root and mutation-acyclicity obstructions:

1. **Sign-coherence and Reading–Speyer properties (`def:cs-ghkk-and-reading-speyer`)**: defines
   skew-symmetrizable and skew-symmetric tropical $c$-vector sign coherence
   (`TauCeti.HasSkewSymmetrizableSignCoherence`, `TauCeti.HasSkewSymmetricSignCoherence`),
   skew-symmetric and skew-symmetrizable principal framed sign coherence
   (`TauCeti.HasSkewSymmetricFramedSignCoherence`,
   `TauCeti.HasSkewSymmetrizableFramedSignCoherence`), the Reading–Speyer acyclic real-root and
   admissible companion property (`TauCeti.HasReadingSpeyerAcyclicRealRoot`), and their universal
   counterparts (`TauCeti.GrossHackingKeelKontsevichSignCoherence`,
   `TauCeti.ReadingSpeyerAcyclicRealRoot`).
2. **Equivalences, unimodular framing, Reading–Speyer consequences, and rank-$\le 2$ validity
   (`thm:cs-hierarchy-and-obstructions`(a)–(c))**: proves equivalence between tropical and principal
   framed sign coherence, unimodular $\mathbb{Z}$-basis and row-nonvanishing consequences, positive
   Cartan norms and companion existence for acyclic mutation classes under the Reading–Speyer
   property, and unconditional validity of all five properties when `Fintype.card I ≤ 2`.
3. **Seven's rank-$4$ real-root, companion, and mutation-acyclicity obstructions
   (`thm:cs-hierarchy-and-obstructions`(d)–(e) and `rem:cs-imaginary-c-vectors`)**: proves initial
   admissibility failure at `w = []`, companion-magnitude failure `|(-2)| ≠ |0|` at `w = [0]`,
   strictly positive imaginary-root $c$-vector `(2, 1, 2, 1)` of Cartan norm `-6` at `w = [0, 1, 2]`
   refuting `HasRealRootYSeedPattern sevenTournamentMatrix d` for every `d`, unconditional
   inaccessibility of `sevenTournamentMatrix` along source-adapted words from acyclic matrices, and
   full mutation-acyclicity obstruction under `HasReadingSpeyerAcyclicRealRoot (Fin 4)`.

## Main declarations

- `TauCeti.HasSkewSymmetrizableSignCoherence`, `TauCeti.HasSkewSymmetricSignCoherence`,
  `TauCeti.HasSkewSymmetricFramedSignCoherence`, `TauCeti.HasSkewSymmetrizableFramedSignCoherence`,
  `TauCeti.HasReadingSpeyerAcyclicRealRoot`, `TauCeti.GrossHackingKeelKontsevichSignCoherence`,
  `TauCeti.ReadingSpeyerAcyclicRealRoot`
- `TauCeti.hasSkewSymmetricSignCoherence_iff_framed`,
  `TauCeti.hasSkewSymmetrizableSignCoherence_iff_framed`,
  `TauCeti.HasSkewSymmetricFramedSignCoherence.framedCMatrix_eq_cMatrix`,
  `TauCeti.HasSkewSymmetricFramedSignCoherence.det_framedCMatrix`,
  `TauCeti.HasSkewSymmetrizableSignCoherence.framedCMatrix_eq_cMatrix`,
  `TauCeti.HasSkewSymmetrizableSignCoherence.det_framedCMatrix`
- `TauCeti.HasReadingSpeyerAcyclicRealRoot.hasRealRootYSeedPattern`,
  `TauCeti.HasReadingSpeyerAcyclicRealRoot.hasSignCoherentYSeedPattern`,
  `TauCeti.HasReadingSpeyerAcyclicRealRoot.framedCMatrix_eq_cMatrix`,
  `TauCeti.HasReadingSpeyerAcyclicRealRoot.cartanBilinForm_self_eq_two_mul`,
  `TauCeti.HasReadingSpeyerAcyclicRealRoot.exists_isAdmissibleQuasiCartanCompanion`
- `TauCeti.hasSkewSymmetrizableSignCoherence_of_card_le_two`,
  `TauCeti.hasSkewSymmetricSignCoherence_of_card_le_two`,
  `TauCeti.hasSkewSymmetrizableFramedSignCoherence_of_card_le_two`,
  `TauCeti.hasSkewSymmetricFramedSignCoherence_of_card_le_two`,
  `TauCeti.hasReadingSpeyerAcyclicRealRoot_of_card_le_two`
- `TauCeti.not_isAdmissibleQuasiCartanCompanion_canonicalSeven_nil`,
  `TauCeti.canonicalYSeedCompanion_sevenTournamentMatrix_zero_one_two`,
  `TauCeti.not_isQuasiCartanCompanion_canonicalSeven_zero`,
  `TauCeti.cMatrix_sevenTournamentMatrix_zero_one_two_three`,
  `TauCeti.canonicalYSeedCompanion_sevenTournamentMatrix_zero_one_two_three_three`,
  `TauCeti.not_isCartanRealRoot_sevenTournamentMatrix_zero_one_two_three`,
  `TauCeti.not_hasRealRootYSeedPattern_sevenTournamentMatrix`,
  `TauCeti.matrixAtWord_ne_sevenTournamentMatrix_of_isSourceAdaptedWord`,
  `TauCeti.matrixAtWord_ne_sevenTournamentMatrix_of_hasReadingSpeyer`,
  `TauCeti.not_isAcyclicDiagram_matrixAtWord_sevenTournamentMatrix_of_hasReadingSpeyer`
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Sign-Coherence and Reading–Speyer Acyclic Real-Root Properties -/

section SignCoherenceDefs

/-- Skew-symmetrizable $c$-vector sign coherence at a finite index set `I`: every skew-symmetrizable
integer matrix `B₀ : Matrix I I ℤ` (with respect to some positive integer symmetrizer `d : I → ℤ`)
has a sign-coherent tropical `Y`-seed pattern. -/
def HasSkewSymmetrizableSignCoherence (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d → HasSignCoherentYSeedPattern B₀

theorem hasSkewSymmetrizableSignCoherence_def (I : Type*) [Fintype I] [DecidableEq I] :
    HasSkewSymmetrizableSignCoherence I =
      ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d →
        HasSignCoherentYSeedPattern B₀ := rfl

/-- Equivalence unfolding `HasSkewSymmetrizableSignCoherence I`. -/
@[grind =]
theorem hasSkewSymmetrizableSignCoherence_iff {I : Type*} [Fintype I] [DecidableEq I] :
    HasSkewSymmetrizableSignCoherence I ↔
      ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d →
        HasSignCoherentYSeedPattern B₀ := Iff.rfl

/-- Skew-symmetric $c$-vector sign coherence at a finite index set `I`: every skew-symmetric
integer matrix `B₀ : Matrix I I ℤ` (modeled via the unit symmetrizer `fun _ ↦ 1`) has a
sign-coherent tropical `Y`-seed pattern. -/
def HasSkewSymmetricSignCoherence (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∀ B₀ : Matrix I I ℤ, B₀.IsSkewSymmetrizer (fun _ ↦ 1) → HasSignCoherentYSeedPattern B₀

theorem hasSkewSymmetricSignCoherence_def (I : Type*) [Fintype I] [DecidableEq I] :
    HasSkewSymmetricSignCoherence I =
      ∀ B₀ : Matrix I I ℤ, B₀.IsSkewSymmetrizer (fun _ ↦ 1) →
        HasSignCoherentYSeedPattern B₀ := rfl

/-- Equivalence unfolding `HasSkewSymmetricSignCoherence I`. -/
@[grind =]
theorem hasSkewSymmetricSignCoherence_iff {I : Type*} [Fintype I] [DecidableEq I] :
    HasSkewSymmetricSignCoherence I ↔
      ∀ B₀ : Matrix I I ℤ, B₀.IsSkewSymmetrizer (fun _ ↦ 1) →
        HasSignCoherentYSeedPattern B₀ := Iff.rfl

/-- Skew-symmetric principal framed sign coherence at an index set `I`: for every skew-symmetric
integer matrix `B₀ : Matrix I I ℤ` and every mutation word `w : List I`, the reachable principal
extended matrix `principalExtendedAtWord B₀ w` is sign-coherent. -/
def HasSkewSymmetricFramedSignCoherence (I : Type*) [DecidableEq I] : Prop :=
  ∀ B₀ : Matrix I I ℤ, B₀.IsSkewSymmetrizer (fun _ ↦ 1) →
    ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w)

theorem hasSkewSymmetricFramedSignCoherence_def (I : Type*) [DecidableEq I] :
    HasSkewSymmetricFramedSignCoherence I =
      ∀ B₀ : Matrix I I ℤ, B₀.IsSkewSymmetrizer (fun _ ↦ 1) →
        ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w) := rfl

/-- Equivalence unfolding `HasSkewSymmetricFramedSignCoherence I`. -/
@[grind =]
theorem hasSkewSymmetricFramedSignCoherence_iff {I : Type*} [DecidableEq I] :
    HasSkewSymmetricFramedSignCoherence I ↔
      ∀ B₀ : Matrix I I ℤ, B₀.IsSkewSymmetrizer (fun _ ↦ 1) →
        ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w) := Iff.rfl

/-- Skew-symmetrizable principal framed sign coherence at an index set `I`: for every
skew-symmetrizable pair `(B₀, d)` on `I` and every mutation word `w : List I`, the reachable
principal extended matrix `principalExtendedAtWord B₀ w` is sign-coherent. -/
def HasSkewSymmetrizableFramedSignCoherence (I : Type*) [DecidableEq I] : Prop :=
  ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d →
    ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w)

theorem hasSkewSymmetrizableFramedSignCoherence_def (I : Type*) [DecidableEq I] :
    HasSkewSymmetrizableFramedSignCoherence I =
      ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d →
        ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w) := rfl

/-- Equivalence unfolding `HasSkewSymmetrizableFramedSignCoherence I`. -/
@[grind =]
theorem hasSkewSymmetrizableFramedSignCoherence_iff {I : Type*} [DecidableEq I] :
    HasSkewSymmetrizableFramedSignCoherence I ↔
      ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d →
        ∀ w : List I, IsSignCoherentExtended (principalExtendedAtWord B₀ w) := Iff.rfl

/-- The Reading–Speyer acyclic real-root and admissible companion property at a finite index set
`I`: for every acyclic `d`-skew-symmetrizable matrix `B₀ : Matrix I I ℤ`, `(B₀, d)` has a real-root
`Y`-seed pattern and `canonicalYSeedCompanion B₀ w` is an admissible quasi-Cartan companion of
`(matrixAtWord B₀ w, d)` at every mutation word `w : List I`. -/
def HasReadingSpeyerAcyclicRealRoot (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d → IsAcyclicDiagram B₀ →
    HasRealRootYSeedPattern B₀ d ∧
      ∀ w : List I, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
        (canonicalYSeedCompanion B₀ w) d

theorem hasReadingSpeyerAcyclicRealRoot_def (I : Type*) [Fintype I] [DecidableEq I] :
    HasReadingSpeyerAcyclicRealRoot I =
      ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d → IsAcyclicDiagram B₀ →
        HasRealRootYSeedPattern B₀ d ∧
          ∀ w : List I, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
            (canonicalYSeedCompanion B₀ w) d := rfl

/-- Equivalence unfolding `HasReadingSpeyerAcyclicRealRoot I`. -/
@[grind =]
theorem hasReadingSpeyerAcyclicRealRoot_iff {I : Type*} [Fintype I] [DecidableEq I] :
    HasReadingSpeyerAcyclicRealRoot I ↔
      ∀ (B₀ : Matrix I I ℤ) (d : I → ℤ), B₀.IsSkewSymmetrizer d → IsAcyclicDiagram B₀ →
        HasRealRootYSeedPattern B₀ d ∧
          ∀ w : List I, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w)
            (canonicalYSeedCompanion B₀ w) d := Iff.rfl

/-- Universal Gross–Hacking–Keel–Kontsevich skew-symmetrizable $c$-vector sign coherence across all
finite index types `Fin n`. -/
def GrossHackingKeelKontsevichSignCoherence : Prop :=
  ∀ n : ℕ, HasSkewSymmetrizableSignCoherence (Fin n)

theorem grossHackingKeelKontsevichSignCoherence_def :
    GrossHackingKeelKontsevichSignCoherence =
      ∀ n : ℕ, HasSkewSymmetrizableSignCoherence (Fin n) := rfl

/-- Equivalence unfolding `GrossHackingKeelKontsevichSignCoherence`. -/
@[grind =]
theorem grossHackingKeelKontsevichSignCoherence_iff :
    GrossHackingKeelKontsevichSignCoherence ↔
      ∀ n : ℕ, HasSkewSymmetrizableSignCoherence (Fin n) := Iff.rfl

/-- Universal Reading–Speyer acyclic real-root and admissible companion property across all finite
index types `Fin n`. -/
def ReadingSpeyerAcyclicRealRoot : Prop :=
  ∀ n : ℕ, HasReadingSpeyerAcyclicRealRoot (Fin n)

theorem readingSpeyerAcyclicRealRoot_def :
    ReadingSpeyerAcyclicRealRoot = ∀ n : ℕ, HasReadingSpeyerAcyclicRealRoot (Fin n) := rfl

/-- Equivalence unfolding `ReadingSpeyerAcyclicRealRoot`. -/
@[grind =]
theorem readingSpeyerAcyclicRealRoot_iff :
    ReadingSpeyerAcyclicRealRoot ↔ ∀ n : ℕ, HasReadingSpeyerAcyclicRealRoot (Fin n) := Iff.rfl

/-- Every vector indexed by a subsingleton type is sign-coherent. -/
@[simp]
theorem isSignCoherentVec_of_subsingleton {I : Type*} [Subsingleton I] (c : I → ℤ) :
    IsSignCoherentVec c := by
  by_cases hne : Nonempty I
  · obtain ⟨i₀⟩ := hne
    rcases le_total 0 (c i₀) with hpos | hneg
    · exact isSignCoherentVec_iff.mpr (Or.inl fun j ↦ Subsingleton.elim j i₀ ▸ hpos)
    · exact isSignCoherentVec_iff.mpr (Or.inr fun j ↦ Subsingleton.elim j i₀ ▸ hneg)
  · exact isSignCoherentVec_iff.mpr (Or.inl fun j ↦ False.elim (hne ⟨j⟩))

end SignCoherenceDefs

/-! ### 2. Tropical-Framed Equivalences, Reindexing, and Unimodular Framing Consequences -/

section EquivalencesAndFraming

/-- Skew-symmetric $c$-vector sign coherence at `I` is equivalent to skew-symmetric principal framed
sign coherence at `I`. -/
theorem hasSkewSymmetricSignCoherence_iff_framed (I : Type*) [Fintype I] [DecidableEq I] :
    HasSkewSymmetricSignCoherence I ↔ HasSkewSymmetricFramedSignCoherence I :=
  forall_congr' fun B₀ ↦ imp_congr_right fun _ ↦
    hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended B₀

/-- Skew-symmetrizable $c$-vector sign coherence at `I` is equivalent to skew-symmetrizable
principal framed sign coherence at `I`. -/
theorem hasSkewSymmetrizableSignCoherence_iff_framed (I : Type*) [Fintype I] [DecidableEq I] :
    HasSkewSymmetrizableSignCoherence I ↔ HasSkewSymmetrizableFramedSignCoherence I :=
  forall_congr' fun B₀ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended B₀

/-- Skew-symmetrizable $c$-vector sign coherence at `I` implies skew-symmetric $c$-vector sign
coherence at `I`. -/
theorem HasSkewSymmetrizableSignCoherence.to_skewSymmetric {I : Type*} [Fintype I] [DecidableEq I]
    (h : HasSkewSymmetrizableSignCoherence I) : HasSkewSymmetricSignCoherence I :=
  fun B₀ hB₀ ↦ h B₀ (fun _ ↦ 1) hB₀

/-- Skew-symmetrizable $c$-vector sign coherence at `I` implies skew-symmetric principal framed sign
coherence at `I`. -/
theorem HasSkewSymmetrizableSignCoherence.to_skewSymmetricFramed {I : Type*} [Fintype I]
    [DecidableEq I] (h : HasSkewSymmetrizableSignCoherence I) :
    HasSkewSymmetricFramedSignCoherence I :=
  (hasSkewSymmetricSignCoherence_iff_framed I).mp h.to_skewSymmetric

/-- Skew-symmetrizable principal framed sign coherence at `I` implies skew-symmetric principal
framed sign coherence at `I`. -/
theorem HasSkewSymmetrizableFramedSignCoherence.to_skewSymmetricFramed {I : Type*} [DecidableEq I]
    (h : HasSkewSymmetrizableFramedSignCoherence I) : HasSkewSymmetricFramedSignCoherence I :=
  fun B₀ hB₀ ↦ h B₀ (fun _ ↦ 1) hB₀

private theorem principalExtendedMatrix_submatrix_equiv {I J : Type*} [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (B₀ : Matrix J J ℤ) :
    (principalExtendedMatrix B₀).submatrix (Equiv.sumCongr e e) e =
      principalExtendedMatrix (B₀.submatrix e e) := by
  ext (i | i) j
  · simp
  · simp [Matrix.one_apply, e.injective.eq_iff]

private theorem principalExtendedAtWord_submatrix_equiv {I J : Type*} [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (B₀ : Matrix J J ℤ) (w : List I) :
    (principalExtendedAtWord B₀ (w.map e)).submatrix (Equiv.sumCongr e e) e =
      principalExtendedAtWord (B₀.submatrix e e) w := by
  induction w using List.reverseRecOn with
  | nil => exact principalExtendedMatrix_submatrix_equiv e B₀
  | append_singleton u k ih =>
    rw [List.map_append, List.map_singleton, principalExtendedAtWord_append_singleton,
      principalExtendedAtWord_append_singleton, ← ih]
    exact (matrixMutation_submatrix (g := e) (Equiv.sumCongr e e).injective
      (fun _ ↦ rfl) (principalExtendedAtWord B₀ (u.map e)) k).symm

private theorem isSignCoherentExtended_submatrix_equiv {I J : Type*} (e : I ≃ J)
    {M : Matrix (J ⊕ J) J ℤ} (hM : IsSignCoherentExtended M) :
    IsSignCoherentExtended (M.submatrix (Equiv.sumCongr e e) e) := by
  intro k
  rcases isSignCoherentVec_iff.mp (hM (e k)) with hpos | hneg
  · exact isSignCoherentVec_iff.mpr (Or.inl fun j ↦ hpos (e j))
  · exact isSignCoherentVec_iff.mpr (Or.inr fun j ↦ hneg (e j))

private theorem hasSkewSymmetricFramedSignCoherence_of_equiv {I J : Type*} [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (hJ : HasSkewSymmetricFramedSignCoherence J) :
    HasSkewSymmetricFramedSignCoherence I := by
  intro B₀ hB₀ w
  have hsub : (B₀.submatrix e.symm e.symm).IsSkewSymmetrizer (fun _ ↦ 1) := hB₀.submatrix e.symm
  have hcoh := isSignCoherentExtended_submatrix_equiv e
    (hJ (B₀.submatrix e.symm e.symm) hsub (w.map e))
  rw [principalExtendedAtWord_submatrix_equiv] at hcoh
  have hmat : (B₀.submatrix e.symm e.symm).submatrix e e = B₀ := by ext i j; simp
  rwa [hmat] at hcoh

/-- Skew-symmetric principal framed sign coherence transfers across any bijection of index types. -/
theorem hasSkewSymmetricFramedSignCoherence_congr {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) :
    HasSkewSymmetricFramedSignCoherence I ↔ HasSkewSymmetricFramedSignCoherence J :=
  ⟨hasSkewSymmetricFramedSignCoherence_of_equiv e.symm,
    hasSkewSymmetricFramedSignCoherence_of_equiv e⟩

private theorem hasSkewSymmetrizableFramedSignCoherence_of_equiv {I J : Type*} [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (hJ : HasSkewSymmetrizableFramedSignCoherence J) :
    HasSkewSymmetrizableFramedSignCoherence I := by
  intro B₀ d hB₀ w
  have hsub : (B₀.submatrix e.symm e.symm).IsSkewSymmetrizer (d ∘ e.symm) :=
    hB₀.submatrix e.symm
  have hcoh := isSignCoherentExtended_submatrix_equiv e
    (hJ (B₀.submatrix e.symm e.symm) (d ∘ e.symm) hsub (w.map e))
  rw [principalExtendedAtWord_submatrix_equiv] at hcoh
  have hmat : (B₀.submatrix e.symm e.symm).submatrix e e = B₀ := by ext i j; simp
  rwa [hmat] at hcoh

/-- Skew-symmetrizable principal framed sign coherence transfers across any bijection of index
types. -/
theorem hasSkewSymmetrizableFramedSignCoherence_congr {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) :
    HasSkewSymmetrizableFramedSignCoherence I ↔ HasSkewSymmetrizableFramedSignCoherence J :=
  ⟨hasSkewSymmetrizableFramedSignCoherence_of_equiv e.symm,
    hasSkewSymmetrizableFramedSignCoherence_of_equiv e⟩

/-- Skew-symmetric $c$-vector sign coherence transfers across any bijection of finite index
types. -/
theorem hasSkewSymmetricSignCoherence_congr {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) :
    HasSkewSymmetricSignCoherence I ↔ HasSkewSymmetricSignCoherence J := by
  rw [hasSkewSymmetricSignCoherence_iff_framed, hasSkewSymmetricSignCoherence_iff_framed]
  exact hasSkewSymmetricFramedSignCoherence_congr e

/-- Skew-symmetrizable $c$-vector sign coherence transfers across any bijection of finite index
types. -/
theorem hasSkewSymmetrizableSignCoherence_congr {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) :
    HasSkewSymmetrizableSignCoherence I ↔ HasSkewSymmetrizableSignCoherence J := by
  rw [hasSkewSymmetrizableSignCoherence_iff_framed, hasSkewSymmetrizableSignCoherence_iff_framed]
  exact hasSkewSymmetrizableFramedSignCoherence_congr e

/-- Universal GHKK sign coherence holds on every finite index type `I`. -/
theorem GrossHackingKeelKontsevichSignCoherence.apply {I : Type*} [Fintype I] [DecidableEq I]
    (h : GrossHackingKeelKontsevichSignCoherence) : HasSkewSymmetrizableSignCoherence I :=
  (hasSkewSymmetrizableSignCoherence_congr (Fintype.equivFin I)).mpr (h (Fintype.card I))

section UnimodularConsequences

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Under `HasSkewSymmetricFramedSignCoherence I`, every skew-symmetric exchange matrix `B₀` has
`framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix` for all `w`. -/
theorem HasSkewSymmetricFramedSignCoherence.framedCMatrix_eq_cMatrix
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  framedCMatrix_principalExtendedAtWord_eq_cMatrix
    ((hasSkewSymmetricSignCoherence_iff_framed I).mpr h B₀ hB₀) w

/-- Under `HasSkewSymmetricFramedSignCoherence I`, `(framedCMatrix (principalExtendedAtWord B₀ w))`
has determinant `(-1) ^ w.length` for every skew-symmetric `B₀` and word `w`. -/
theorem HasSkewSymmetricFramedSignCoherence.det_framedCMatrix
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w, det_cMatrix_ySeedAtWord]

/-- Under `HasSkewSymmetricFramedSignCoherence I`, `(framedCMatrix (principalExtendedAtWord B₀ w))`
has determinant `1` or `-1` for every skew-symmetric `B₀` and word `w`. -/
theorem HasSkewSymmetricFramedSignCoherence.det_framedCMatrix_eq_one_or_neg_one
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w]
  exact det_cMatrix_ySeedAtWord_eq_one_or_neg_one B₀ w

/-- Under `HasSkewSymmetricFramedSignCoherence I`, `framedCMatrix (principalExtendedAtWord B₀ w)` is
unimodular over `ℤ` for every skew-symmetric `B₀` and word `w`. -/
theorem HasSkewSymmetricFramedSignCoherence.isUnit_det_framedCMatrix
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w]
  exact isUnit_det_cMatrix_ySeedAtWord B₀ w

/-- Under `HasSkewSymmetrizableSignCoherence I`, every skew-symmetrizable exchange matrix `B₀` has
sign-coherent principal extended matrices `principalExtendedAtWord B₀ w` for all `w`. -/
theorem HasSkewSymmetrizableSignCoherence.isSignCoherentExtended
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ w) :=
  (hasSkewSymmetrizableSignCoherence_iff_framed I).mp h B₀ d hB₀ w

/-- Under `HasSkewSymmetrizableSignCoherence I`, every skew-symmetrizable exchange matrix `B₀` has
`framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix` for all `w`. -/
theorem HasSkewSymmetrizableSignCoherence.framedCMatrix_eq_cMatrix
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  framedCMatrix_principalExtendedAtWord_eq_cMatrix (h B₀ d hB₀) w

/-- Under `HasSkewSymmetrizableSignCoherence I`, `(framedCMatrix (principalExtendedAtWord B₀ w))`
has determinant `(-1) ^ w.length` for every skew-symmetrizable `B₀` and word `w`. -/
theorem HasSkewSymmetrizableSignCoherence.det_framedCMatrix
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w, det_cMatrix_ySeedAtWord]

/-- Under `HasSkewSymmetrizableSignCoherence I`, `(framedCMatrix (principalExtendedAtWord B₀ w))`
has determinant `1` or `-1` for every skew-symmetrizable `B₀` and word `w`. -/
theorem HasSkewSymmetrizableSignCoherence.det_framedCMatrix_eq_one_or_neg_one
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w]
  exact det_cMatrix_ySeedAtWord_eq_one_or_neg_one B₀ w

/-- Under `HasSkewSymmetrizableSignCoherence I`, `framedCMatrix (principalExtendedAtWord B₀ w)` is
unimodular over `ℤ` for every skew-symmetrizable `B₀` and word `w`. -/
theorem HasSkewSymmetrizableSignCoherence.isUnit_det_framedCMatrix
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w]
  exact isUnit_det_cMatrix_ySeedAtWord B₀ w

/-- Under `HasSkewSymmetrizableSignCoherence I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent for every
skew-symmetrizable `B₀` and word `w`. -/
theorem HasSkewSymmetrizableSignCoherence.linearIndependent_framedCMatrix
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) := by
  simpa only [h.framedCMatrix_eq_cMatrix hB₀ w] using linearIndependent_ySeedAtWord_cMatrix B₀ w

/-- Under `HasSkewSymmetrizableSignCoherence I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ` for every skew-symmetrizable
`B₀` and word `w`. -/
theorem HasSkewSymmetrizableSignCoherence.span_framedCMatrix_eq_top
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    Submodule.span ℤ
      (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ := by
  simpa only [h.framedCMatrix_eq_cMatrix hB₀ w] using span_ySeedAtWord_cMatrix_eq_top B₀ w

/-- Under `HasSkewSymmetrizableSignCoherence I`, every row of
`framedCMatrix (principalExtendedAtWord B₀ w)` is nonzero for every skew-symmetrizable `B₀` and
word `w`. -/
theorem HasSkewSymmetrizableSignCoherence.framedCMatrix_ne_zero
    (h : HasSkewSymmetrizableSignCoherence I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ w]
  exact ySeedAtWord_cMatrix_ne_zero B₀ w i

end UnimodularConsequences

section FramedFiniteConsequences

variable {I : Type*} [Finite I] [DecidableEq I]

/-- Under `HasSkewSymmetricFramedSignCoherence I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent for every skew-symmetric
`B₀` and word `w`. -/
theorem HasSkewSymmetricFramedSignCoherence.linearIndependent_framedCMatrix
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) := by
  let _ : Fintype I := Fintype.ofFinite I
  simpa only [h.framedCMatrix_eq_cMatrix hB₀ w] using linearIndependent_ySeedAtWord_cMatrix B₀ w

/-- Under `HasSkewSymmetricFramedSignCoherence I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ` for every skew-symmetric `B₀`
and word `w`. -/
theorem HasSkewSymmetricFramedSignCoherence.span_framedCMatrix_eq_top
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) :
    Submodule.span ℤ
      (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ := by
  let _ : Fintype I := Fintype.ofFinite I
  simpa only [h.framedCMatrix_eq_cMatrix hB₀ w] using span_ySeedAtWord_cMatrix_eq_top B₀ w

/-- Under `HasSkewSymmetricFramedSignCoherence I`, every row of
`framedCMatrix (principalExtendedAtWord B₀ w)` is nonzero for every skew-symmetric `B₀` and word
`w`. -/
theorem HasSkewSymmetricFramedSignCoherence.framedCMatrix_ne_zero
    (h : HasSkewSymmetricFramedSignCoherence I) {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) (w : List I) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  (h.linearIndependent_framedCMatrix hB₀ w).ne_zero i

end FramedFiniteConsequences

end EquivalencesAndFraming

/-! ### 3. Consequences of Reading–Speyer and Unconditional Rank-At-Most-Two Validity -/

section ReadingSpeyerAndRankTwo

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every acyclic `d`-skew-symmetrizable matrix `B₀` has
a real-root `Y`-seed pattern. -/
theorem HasReadingSpeyerAcyclicRealRoot.hasRealRootYSeedPattern
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasRealRootYSeedPattern B₀ d :=
  (h B₀ d hB₀ hacyc).1

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, for every acyclic `d`-skew-symmetrizable `B₀` and
word `w`, `canonicalYSeedCompanion B₀ w` is an admissible quasi-Cartan companion of
`(matrixAtWord B₀ w, d)`. -/
theorem HasReadingSpeyerAcyclicRealRoot.isAdmissibleQuasiCartanCompanion
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
  (h B₀ d hB₀ hacyc).2 w

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every acyclic `d`-skew-symmetrizable matrix `B₀` has
a sign-coherent tropical `Y`-seed pattern. -/
theorem HasReadingSpeyerAcyclicRealRoot.hasSignCoherentYSeedPattern
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasSignCoherentYSeedPattern B₀ :=
  (h.hasRealRootYSeedPattern hB₀ hacyc).hasSignCoherentYSeedPattern

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every principal extended matrix reached from an
acyclic `d`-skew-symmetrizable `B₀` is sign-coherent. -/
theorem HasReadingSpeyerAcyclicRealRoot.isSignCoherentExtended
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ w) :=
  (hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended B₀).mp
    (h.hasSignCoherentYSeedPattern hB₀ hacyc) w

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, `framedCMatrix (principalExtendedAtWord B₀ w)` equals
`(ySeedAtWord B₀ w).cMatrix` for every acyclic `d`-skew-symmetrizable `B₀` and word `w`. -/
theorem HasReadingSpeyerAcyclicRealRoot.framedCMatrix_eq_cMatrix
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  framedCMatrix_principalExtendedAtWord_eq_cMatrix (h.hasSignCoherentYSeedPattern hB₀ hacyc) w

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, `(framedCMatrix (principalExtendedAtWord B₀ w)).det`
equals `(-1) ^ w.length` for every acyclic `d`-skew-symmetrizable `B₀` and word `w`. -/
theorem HasReadingSpeyerAcyclicRealRoot.det_framedCMatrix
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length := by
  rw [h.framedCMatrix_eq_cMatrix hB₀ hacyc w, det_cMatrix_ySeedAtWord]

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent for every acyclic
`d`-skew-symmetrizable `B₀` and word `w`. -/
theorem HasReadingSpeyerAcyclicRealRoot.linearIndependent_framedCMatrix
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) := by
  simpa only [h.framedCMatrix_eq_cMatrix hB₀ hacyc w] using
    linearIndependent_ySeedAtWord_cMatrix B₀ w

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ` for every acyclic
`d`-skew-symmetrizable `B₀` and word `w`. -/
theorem HasReadingSpeyerAcyclicRealRoot.span_framedCMatrix_eq_top
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    Submodule.span ℤ
      (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ := by
  simpa only [h.framedCMatrix_eq_cMatrix hB₀ hacyc w] using span_ySeedAtWord_cMatrix_eq_top B₀ w

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every `c`-vector of an acyclic `d`-skew-symmetrizable
matrix `B₀` lies in `W(A(B₀)) · e_i` and is strictly positive or strictly negative. -/
theorem HasReadingSpeyerAcyclicRealRoot.pos_or_neg_cMatrix
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    0 < (ySeedAtWord B₀ w).cMatrix i ∨ (ySeedAtWord B₀ w).cMatrix i < 0 :=
  pos_or_neg_of_isCartanRealRoot (cartanCounterpart_apply_self B₀)
    (fun _ _ hij ↦ cartanCounterpart_nonpos_of_ne B₀ hij)
    (fun _ _ ↦ hB₀.cartanCounterpart_eq_zero_iff)
    ⟨i, (h.hasRealRootYSeedPattern hB₀ hacyc w).isCartanRealRootOf i⟩

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every `i`-th `c`-vector of an acyclic
`d`-skew-symmetrizable `B₀` has squared Cartan norm `2 * d i`. -/
theorem HasReadingSpeyerAcyclicRealRoot.cartanBilinForm_self_eq_two_mul
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix i)
      ((ySeedAtWord B₀ w).cMatrix i) = 2 * d i :=
  cartanBilinForm_self_of_isCartanRealRootOf (cartanCounterpart B₀)
    (cartanCounterpart_apply_self B₀) hB₀.symmetrizes_cartanCounterpart
    ((h.hasRealRootYSeedPattern hB₀ hacyc w).isCartanRealRootOf i)

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every `c`-vector of an acyclic `d`-skew-symmetrizable
`B₀` has strictly positive squared Cartan norm. -/
theorem HasReadingSpeyerAcyclicRealRoot.cartanBilinForm_self_pos
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    0 < cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix i)
      ((ySeedAtWord B₀ w).cMatrix i) := by
  rw [h.cartanBilinForm_self_eq_two_mul hB₀ hacyc w i]
  have hdi := hB₀.pos i
  omega

/-- Under `HasReadingSpeyerAcyclicRealRoot I`, every `matrixAtWord B₀ w` in the mutation class of
an acyclic `d`-skew-symmetrizable `B₀` admits an admissible quasi-Cartan companion. -/
theorem HasReadingSpeyerAcyclicRealRoot.exists_isAdmissibleQuasiCartanCompanion
    (h : HasReadingSpeyerAcyclicRealRoot I) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    ∃ A : Matrix I I ℤ, IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A d :=
  ⟨canonicalYSeedCompanion B₀ w, h.isAdmissibleQuasiCartanCompanion hB₀ hacyc w⟩

/-- Unconditional skew-symmetrizable $c$-vector sign coherence in rank `Fintype.card I ≤ 2`. -/
theorem hasSkewSymmetrizableSignCoherence_of_card_le_two (hcard : Fintype.card I ≤ 2) :
    HasSkewSymmetrizableSignCoherence I :=
  fun _ _ hB₀ ↦ hasSignCoherentYSeedPattern_of_card_le_two hcard hB₀

/-- Unconditional skew-symmetric $c$-vector sign coherence in rank `Fintype.card I ≤ 2`. -/
theorem hasSkewSymmetricSignCoherence_of_card_le_two (hcard : Fintype.card I ≤ 2) :
    HasSkewSymmetricSignCoherence I :=
  (hasSkewSymmetrizableSignCoherence_of_card_le_two hcard).to_skewSymmetric

/-- Unconditional skew-symmetrizable principal framed sign coherence when `Fintype.card I ≤ 2`. -/
theorem hasSkewSymmetrizableFramedSignCoherence_of_card_le_two (hcard : Fintype.card I ≤ 2) :
    HasSkewSymmetrizableFramedSignCoherence I :=
  (hasSkewSymmetrizableSignCoherence_iff_framed I).mp
    (hasSkewSymmetrizableSignCoherence_of_card_le_two hcard)

/-- Unconditional skew-symmetric principal framed sign coherence in rank `Fintype.card I ≤ 2`. -/
theorem hasSkewSymmetricFramedSignCoherence_of_card_le_two (hcard : Fintype.card I ≤ 2) :
    HasSkewSymmetricFramedSignCoherence I :=
  (hasSkewSymmetrizableSignCoherence_of_card_le_two hcard).to_skewSymmetricFramed

/-- Unconditional Reading–Speyer acyclic real-root and admissible companion property in rank
`Fintype.card I ≤ 2`. -/
theorem hasReadingSpeyerAcyclicRealRoot_of_card_le_two (hcard : Fintype.card I ≤ 2) :
    HasReadingSpeyerAcyclicRealRoot I :=
  fun _ _ hB₀ _ ↦ ⟨hasRealRootYSeedPattern_of_card_le_two hcard hB₀,
    isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_card_le_two hcard hB₀⟩

/-- Unconditional skew-symmetrizable $c$-vector sign coherence on `Fin 2`. -/
theorem hasSkewSymmetrizableSignCoherence_fin_two : HasSkewSymmetrizableSignCoherence (Fin 2) :=
  hasSkewSymmetrizableSignCoherence_of_card_le_two (by decide)

/-- Unconditional skew-symmetrizable principal framed sign coherence on `Fin 2`. -/
theorem hasSkewSymmetrizableFramedSignCoherence_fin_two :
    HasSkewSymmetrizableFramedSignCoherence (Fin 2) :=
  hasSkewSymmetrizableFramedSignCoherence_of_card_le_two (by decide)

/-- Unconditional Reading–Speyer acyclic real-root and admissible companion property on `Fin 2`. -/
theorem hasReadingSpeyerAcyclicRealRoot_fin_two : HasReadingSpeyerAcyclicRealRoot (Fin 2) :=
  hasReadingSpeyerAcyclicRealRoot_of_card_le_two (by decide)

end ReadingSpeyerAndRankTwo

/-! ### 4. Seven's Real-Root, Companion, and Mutation-Acyclicity Obstructions on `Fin 4` -/

section SevenObstructions

/-- At the empty word `[]`, the canonical companion of `sevenTournamentMatrix` is not an admissible
quasi-Cartan companion of `(sevenTournamentMatrix, d)` for any `d : Fin 4 → ℤ`. -/
theorem not_isAdmissibleQuasiCartanCompanion_canonicalSeven_nil (d : Fin 4 → ℤ) :
    ¬ IsAdmissibleQuasiCartanCompanion sevenTournamentMatrix
      (canonicalYSeedCompanion sevenTournamentMatrix []) d :=
  not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix _ d

/-- Mutating Seven's rank-$4$ tournament matrix at direction `0` annihilates the `(1, 2)`-entry. -/
theorem matrixAtWord_sevenTournamentMatrix_zero_one_two :
    matrixAtWord sevenTournamentMatrix [0] 1 2 = 0 := by
  rw [matrixAtWord_singleton, squareMatrixMutation_apply_of_ne (by decide) (by decide)]
  simp

private theorem matrixAtWord_sevenTournamentMatrix_zero_entries :
    matrixAtWord sevenTournamentMatrix [0] 1 3 = 1 ∧
      matrixAtWord sevenTournamentMatrix [0] 2 1 = 0 ∧
      matrixAtWord sevenTournamentMatrix [0] 2 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matrixAtWord_singleton, squareMatrixMutation_apply_of_ne (by decide) (by decide)]; simp
  · rw [matrixAtWord_singleton, squareMatrixMutation_apply_of_ne (by decide) (by decide)]; simp
  · rw [matrixAtWord_singleton, squareMatrixMutation_apply_of_ne (by decide) (by decide)]; simp

private theorem matrixAtWord_sevenTournamentMatrix_zero_one_two_three :
    matrixAtWord sevenTournamentMatrix [0, 1] 2 3 = 2 := by
  obtain ⟨h13, h21, h23⟩ := matrixAtWord_sevenTournamentMatrix_zero_entries
  rw [show ([0, 1] : List (Fin 4)) = [0] ++ [1] from rfl, matrixAtWord_append,
    matrixAtWord_singleton, squareMatrixMutation_apply_of_ne (by decide) (by decide),
    h23, h21, h13]
  simp

private theorem cMatrix_sevenTournamentMatrix_zero_apply {i : Fin 4} (hi : i ≠ 0) (j : Fin 4) :
    (ySeedAtWord sevenTournamentMatrix [0]).cMatrix i j =
      (1 : Matrix (Fin 4) (Fin 4) ℤ) i j +
        (sevenTournamentMatrix 0 i)⁺ * (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 j := by
  have hsign0 : cVectorSign ((1 : Matrix (Fin 4) (Fin 4) ℤ) 0) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨0, by simp⟩
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
    initialYSeed_exchange, cMatrixMutation_apply_of_ne hi, hsign0, one_mul]

/-- After mutating Seven's tournament matrix at `[0]`, the second $c$-vector (index `1`) is
`(1, 1, 0, 0)`. -/
theorem cMatrix_sevenTournamentMatrix_zero_one :
    (ySeedAtWord sevenTournamentMatrix [0]).cMatrix 1 = ![1, 1, 0, 0] := by
  ext j; rw [cMatrix_sevenTournamentMatrix_zero_apply (by decide)]
  fin_cases j <;> simp [Matrix.one_apply]

/-- After mutating Seven's tournament matrix at `[0]`, the third $c$-vector (index `2`) is
`(0, 0, 1, 0)`. -/
theorem cMatrix_sevenTournamentMatrix_zero_two :
    (ySeedAtWord sevenTournamentMatrix [0]).cMatrix 2 = ![0, 0, 1, 0] := by
  ext j; rw [cMatrix_sevenTournamentMatrix_zero_apply (by decide)]
  fin_cases j <;> simp [Matrix.one_apply]

private theorem cMatrix_sevenTournamentMatrix_zero_three :
    (ySeedAtWord sevenTournamentMatrix [0]).cMatrix 3 = ![1, 0, 0, 1] := by
  ext j; rw [cMatrix_sevenTournamentMatrix_zero_apply (by decide)]
  fin_cases j <;> simp [Matrix.one_apply]

/-- At `w = [0]`, the Cartan pairing between the second and third $c$-vectors of Seven's tournament
matrix is `-2`. -/
theorem cartanBilinForm_sevenTournamentMatrix_zero_one_two :
    cartanBilinForm (cartanCounterpart sevenTournamentMatrix) (fun _ ↦ 1)
      ((ySeedAtWord sevenTournamentMatrix [0]).cMatrix 1)
      ((ySeedAtWord sevenTournamentMatrix [0]).cMatrix 2) = -2 := by
  rw [cMatrix_sevenTournamentMatrix_zero_one, cMatrix_sevenTournamentMatrix_zero_two,
    cartanBilinForm_def]
  simp [Fin.sum_univ_four]

/-- At `w = [0]`, the `(1, 2)`-entry of `canonicalYSeedCompanion sevenTournamentMatrix [0]` equals
`-2`. -/
theorem canonicalYSeedCompanion_sevenTournamentMatrix_zero_one_two :
    canonicalYSeedCompanion sevenTournamentMatrix [0] 1 2 = -2 := by
  have h := mul_canonicalYSeedCompanion_eq_cartanBilinForm isSkewSymmetrizer_sevenTournamentMatrix
    [0] 1 2
  rw [one_mul, cartanBilinForm_sevenTournamentMatrix_zero_one_two] at h
  exact h

/-- At `w = [0]`, `|canonicalYSeedCompanion sevenTournamentMatrix [0] 1 2|` disagrees with
`|matrixAtWord sevenTournamentMatrix [0] 1 2|`. -/
theorem abs_canonicalSeven_ne_abs_matrixAtWord_sevenTournamentMatrix_zero :
    |canonicalYSeedCompanion sevenTournamentMatrix [0] 1 2| ≠
      |matrixAtWord sevenTournamentMatrix [0] 1 2| := by
  rw [canonicalYSeedCompanion_sevenTournamentMatrix_zero_one_two,
    matrixAtWord_sevenTournamentMatrix_zero_one_two]
  decide

/-- At `w = [0]`, `canonicalYSeedCompanion sevenTournamentMatrix [0]` is not a quasi-Cartan
companion of `matrixAtWord sevenTournamentMatrix [0]` for any `d : Fin 4 → ℤ`. -/
theorem not_isQuasiCartanCompanion_canonicalSeven_zero (d : Fin 4 → ℤ) :
    ¬ IsQuasiCartanCompanion (matrixAtWord sevenTournamentMatrix [0])
      (canonicalYSeedCompanion sevenTournamentMatrix [0]) d := fun hq ↦
  abs_canonicalSeven_ne_abs_matrixAtWord_sevenTournamentMatrix_zero (hq.abs_offDiag 1 2 (by decide))

private theorem cMatrix_sevenTournamentMatrix_zero_one_rows :
    (ySeedAtWord sevenTournamentMatrix [0, 1]).cMatrix 2 = ![0, 0, 1, 0] ∧
      (ySeedAtWord sevenTournamentMatrix [0, 1]).cMatrix 3 = ![2, 1, 0, 1] := by
  have hsign1 : cVectorSign ((ySeedAtWord sevenTournamentMatrix [0]).cMatrix 1) = 1 := by
    rw [cMatrix_sevenTournamentMatrix_zero_one]
    exact cVectorSign_eq_one_iff.mpr ⟨0, by simp⟩
  refine ⟨?_, ?_⟩
  · ext j
    rw [show ([0, 1] : List (Fin 4)) = [0] ++ [1] from rfl, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne (by decide), hsign1,
      matrixAtWord_sevenTournamentMatrix_zero_one_two,
      cMatrix_sevenTournamentMatrix_zero_two, cMatrix_sevenTournamentMatrix_zero_one]
    fin_cases j <;> simp
  · ext j
    rw [show ([0, 1] : List (Fin 4)) = [0] ++ [1] from rfl, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
      cMatrixMutation_apply_of_ne (by decide), hsign1,
      matrixAtWord_sevenTournamentMatrix_zero_entries.1,
      cMatrix_sevenTournamentMatrix_zero_three, cMatrix_sevenTournamentMatrix_zero_one]
    fin_cases j <;> simp

/-- At the length-$3$ word `w = [0, 1, 2]`, the fourth $c$-vector (index `3`) of Seven's tournament
matrix equals `(2, 1, 2, 1)`. -/
theorem cMatrix_sevenTournamentMatrix_zero_one_two_three :
    (ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3 = ![2, 1, 2, 1] := by
  obtain ⟨hC2, hC3⟩ := cMatrix_sevenTournamentMatrix_zero_one_rows
  have hsign2 : cVectorSign ((ySeedAtWord sevenTournamentMatrix [0, 1]).cMatrix 2) = 1 := by
    rw [hC2]
    exact cVectorSign_eq_one_iff.mpr ⟨2, by simp⟩
  ext j
  rw [show ([0, 1, 2] : List (Fin 4)) = [0, 1] ++ [2] from rfl, ySeedAtWord_append_singleton,
    TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
    cMatrixMutation_apply_of_ne (by decide), hsign2,
    matrixAtWord_sevenTournamentMatrix_zero_one_two_three, hC3, hC2]
  fin_cases j <;> simp

/-- Every coordinate of `(ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3` is strictly
positive. -/
theorem pos_cMatrix_sevenTournamentMatrix_zero_one_two_three (j : Fin 4) :
    0 < (ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3 j := by
  rw [cMatrix_sevenTournamentMatrix_zero_one_two_three]
  fin_cases j <;> simp

/-- Although `(ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3 = (2, 1, 2, 1)` lies outside
the Kac–Moody real root system, it remains sign-coherent. -/
theorem isSignCoherentVec_cMatrix_sevenTournamentMatrix_zero_one_two_three :
    IsSignCoherentVec ((ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3) :=
  isSignCoherentVec_iff.mpr
    (Or.inl fun j ↦ (pos_cMatrix_sevenTournamentMatrix_zero_one_two_three j).le)

/-- The fourth $c$-vector `(2, 1, 2, 1)` of Seven's tournament matrix at `w = [0, 1, 2]` has
negative squared Cartan norm `-6` with respect to `cartanCounterpart sevenTournamentMatrix`. -/
theorem cartanBilinForm_sevenTournamentMatrix_zero_one_two_three :
    cartanBilinForm (cartanCounterpart sevenTournamentMatrix) (fun _ ↦ 1)
      ((ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3)
      ((ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3) = -6 := by
  rw [cMatrix_sevenTournamentMatrix_zero_one_two_three, cartanBilinForm_def]
  simp [Fin.sum_univ_four]

/-- At `w = [0, 1, 2]`, the `(3, 3)`-diagonal entry of
`canonicalYSeedCompanion sevenTournamentMatrix [0, 1, 2]` equals `-6`. -/
theorem canonicalYSeedCompanion_sevenTournamentMatrix_zero_one_two_three_three :
    canonicalYSeedCompanion sevenTournamentMatrix [0, 1, 2] 3 3 = -6 := by
  have h := mul_canonicalYSeedCompanion_eq_cartanBilinForm isSkewSymmetrizer_sevenTournamentMatrix
    [0, 1, 2] 3 3
  rw [one_mul, cartanBilinForm_sevenTournamentMatrix_zero_one_two_three] at h
  exact h

/-- The fourth $c$-vector `(2, 1, 2, 1)` of Seven's tournament matrix at `w = [0, 1, 2]` is not a
real root of `cartanCounterpart sevenTournamentMatrix`. -/
theorem not_isCartanRealRoot_sevenTournamentMatrix_zero_one_two_three :
    ¬ IsCartanRealRoot (cartanCounterpart sevenTournamentMatrix)
      (cartanCounterpart_apply_self sevenTournamentMatrix)
      ((ySeedAtWord sevenTournamentMatrix [0, 1, 2]).cMatrix 3) := by
  intro hroot
  rw [isCartanRealRoot_def] at hroot
  obtain ⟨i, hi⟩ := hroot
  have hnorm := cartanBilinForm_self_of_isCartanRealRootOf
    (cartanCounterpart sevenTournamentMatrix)
    (cartanCounterpart_apply_self sevenTournamentMatrix)
    isSkewSymmetrizer_sevenTournamentMatrix.symmetrizes_cartanCounterpart hi
  rw [cartanBilinForm_sevenTournamentMatrix_zero_one_two_three] at hnorm
  omega

/-- Seven's skew-symmetric tournament matrix fails `HasRealRootYSeedPattern` for every weight family
`d : Fin 4 → ℤ`. -/
theorem not_hasRealRootYSeedPattern_sevenTournamentMatrix (d : Fin 4 → ℤ) :
    ¬ HasRealRootYSeedPattern sevenTournamentMatrix d := by
  intro hpat
  apply not_isCartanRealRoot_sevenTournamentMatrix_zero_one_two_three
  rw [isCartanRealRoot_def]
  exact ⟨3, (hpat [0, 1, 2]).isCartanRealRootOf 3⟩

/-- Genuine skew-symmetrizable separation witness on `Fin 4`: `sevenTournamentMatrix` is
skew-symmetric (`d = (1, 1, 1, 1)`) yet fails `HasRealRootYSeedPattern` for every `d`. -/
theorem exists_isSkewSymmetrizer_not_hasRealRootYSeedPattern :
    ∃ B₀ : Matrix (Fin 4) (Fin 4) ℤ,
      B₀.IsSkewSymmetrizer (fun _ ↦ 1) ∧ ∀ d : Fin 4 → ℤ, ¬ HasRealRootYSeedPattern B₀ d :=
  ⟨sevenTournamentMatrix, isSkewSymmetrizer_sevenTournamentMatrix,
    not_hasRealRootYSeedPattern_sevenTournamentMatrix⟩

/-- Unconditional source-adapted mutation obstruction: no acyclic matrix `B₀` on `Fin 4` can reach
`sevenTournamentMatrix` along any source-adapted mutation word `v`. -/
theorem matrixAtWord_ne_sevenTournamentMatrix_of_isSourceAdaptedWord
    {B₀ : Matrix (Fin 4) (Fin 4) ℤ} (hacyc : IsAcyclicDiagram B₀) {v : List (Fin 4)}
    (hv : IsSourceAdaptedWord B₀ v) :
    matrixAtWord B₀ v ≠ sevenTournamentMatrix := fun heq ↦
  not_isAcyclicDiagram_sevenTournamentMatrix (heq ▸ hv.isAcyclicDiagram hacyc)

/-- Conditional full mutation-class obstruction from acyclic matrices: under
`HasReadingSpeyerAcyclicRealRoot (Fin 4)`, no acyclic `d`-skew-symmetrizable matrix `B₀` on `Fin 4`
can reach `sevenTournamentMatrix` along any mutation word `v : List (Fin 4)`. -/
theorem matrixAtWord_ne_sevenTournamentMatrix_of_hasReadingSpeyer
    (hRS : HasReadingSpeyerAcyclicRealRoot (Fin 4)) {B₀ : Matrix (Fin 4) (Fin 4) ℤ}
    {d : Fin 4 → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : List (Fin 4)) :
    matrixAtWord B₀ v ≠ sevenTournamentMatrix := by
  intro heq
  have hadm := hRS.isAdmissibleQuasiCartanCompanion hB₀ hacyc v
  rw [heq] at hadm
  exact not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix _ d hadm

/-- Under `HasReadingSpeyerAcyclicRealRoot (Fin 4)`, every matrix in the mutation class of
`sevenTournamentMatrix` is non-acyclic. -/
theorem not_isAcyclicDiagram_matrixAtWord_sevenTournamentMatrix_of_hasReadingSpeyer
    (hRS : HasReadingSpeyerAcyclicRealRoot (Fin 4)) (w : List (Fin 4)) :
    ¬ IsAcyclicDiagram (matrixAtWord sevenTournamentMatrix w) := fun hacyc ↦
  matrixAtWord_ne_sevenTournamentMatrix_of_hasReadingSpeyer hRS
    (isSkewSymmetrizer_sevenTournamentMatrix.matrixAtWord w) hacyc w.reverse
    (matrixAtWord_reverse_matrixAtWord sevenTournamentMatrix w)

/-- For every `d`-skew-symmetrizable matrix `B₀` on `Fin 4` with acyclic diagram and every
source-adapted word `v : List (Fin 4)` for `B₀`, `matrixAtWord B₀ v ≠ sevenTournamentMatrix` and
`canonicalYSeedCompanion B₀ v` is not an admissible quasi-Cartan companion of
`(sevenTournamentMatrix, d)`. -/
theorem matrixAtWord_ne_sevenTournamentMatrix_for_all_skewSymmetrizer_sourceAdapted
    {B₀ : Matrix (Fin 4) (Fin 4) ℤ} {d : Fin 4 → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) {v : List (Fin 4)} (hv : IsSourceAdaptedWord B₀ v) :
    matrixAtWord B₀ v ≠ sevenTournamentMatrix ∧
      ¬ IsAdmissibleQuasiCartanCompanion sevenTournamentMatrix
        (canonicalYSeedCompanion B₀ v) d :=
  ⟨matrixAtWord_ne_sevenTournamentMatrix_of_isSourceAdaptedWord hacyc hv,
    by rw [hv.canonicalYSeedCompanion_eq hB₀]
       exact not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix _ d⟩

end SevenObstructions

end TauCeti
