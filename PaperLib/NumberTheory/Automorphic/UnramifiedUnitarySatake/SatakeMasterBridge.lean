module

public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.QuasiSplitForm
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SplitTorusUnipotent
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SphericalHeckeAlgebra
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.ConstantTermHom
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.RelativeWeylInvariant
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SatakeBaseChange
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.InertCartanModulus
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.DominantSatakeBasis

/-!
# Borelian Half-Modulus Bridge and Cartier's Unramified Unitary Satake Isomorphism

This module bridges the group-level quasi-split unitary group and root-subgroup parameterizations
(`QuasiSplitForm`, `SplitTorusUnipotent`) with the Borelian unipotent Lie algebra and inert
half-modulus character (`InertCartanModulus`), constructs the $W_0(r)$-equivariant Laurent algebra
bridge between `RelativeWeylInvariant` and `DominantSatakeBasis`, and proves Cartier's unramified
unitary Satake isomorphism (`unitarySatakeWeylAlgEquiv`, `unitarySatakePolyAlgEquiv`, Cartier,
*Proc. Sympos. Pure Math.* **33.1** (1979), Theorem 4.1, pp. 139–144) together with its canonical
Weyl-extended torus instantiation and rank-$1$ ($U(2)$, $U(3)$) Macdonald–Cartier Joukowsky models.

## Main definitions and theorems

* **Quasi-split unitary Borelian synthesis and inert half-modulus** (`Section 1`):
  `antidiagForm_eq_antiDiagMat`, `conjTrans_eq_inertConjTrans`, `fixedSubringInvolution`,
  `skewTraceZero_eq_traceZeroAddSubgroup`, `sub_one_mem_unitaryBorelUnipSubmodule_of_sq_zero`,
  `leviRootHom_sub_one_mem_unitaryBorelUnip`, `siegelRootHom_sub_one_mem_unitaryBorelUnip`,
  `longRootHom_sub_one_mem_unitaryBorelUnip`, `splitCartanGL`, `splitCartanUnitaryHom`,
  `splitCartanUnitaryHom_even_eq`, `splitCartanUnitaryHom_odd_eq`,
  `conj_splitCartanUnitaryHom_mem_unitaryBorelUnip`, `splitCartanCocharHom`,
  `inertHalfModulus_borel_synthesis`, `gaussUnitary2_borel_modulus_witness`.
* **Weyl-invariant bridge and Cartier's Satake isomorphism** (`Section 2`):
  `torusLaurentAddEquiv`, `weylInvariantBridgeEquiv`,
  `coe_weylInvariantBridgeEquiv_symm_orbitBasisElem`, `unramifiedHalfModulus`,
  `unitaryTorusSatakeHom`, `unitarySatakeWeylAlgEquiv`, `unitarySatakePolyAlgEquiv`,
  `mul_comm_of_unitarySatakeTriangular`, `WeylTorusGroup`,
  `canonicalUnitarySatakeWeylEquiv`, `canonicalUnitarySatakePolyEquiv`,
  `joukowskyLaurentEquiv_u2Poly`, `joukowskyLaurentEquiv_u3Poly`, `u2MacdonaldJoukowskyEquiv`,
  `u3MacdonaldJoukowskyEquiv`, `rankOne_satake_and_affineBorel_witness`.
-/

@[expose] public section

namespace UnramifiedUnitarySatake.SatakeMasterBridge

open Polynomial

/-! ### 1. Quasi-Split Unitary Group, Borelian Root Multiplicity, and Inert Half-Modulus -/

section BorelianModulusSynthesis

/-- Exact equality between `QuasiSplitForm.antidiagForm` and `InertCartanModulus.antiDiagMat`. -/
theorem antidiagForm_eq_antiDiagMat (n : ℕ) (E : Type*) [Semiring E] :
    QuasiSplitForm.antidiagForm n E = InertCartanModulus.antiDiagMat n E := by
  ext i j
  rw [QuasiSplitForm.antidiagForm_apply, InertCartanModulus.antiDiagMat_apply]
  have hrev : (i = Fin.rev j) ↔ (j = Fin.rev i) := by rw [← Fin.rev_eq_iff, eq_comm]
  simp only [hrev]

/-- Exact equality between `QuasiSplitForm.conjTrans` and `InertCartanModulus.conjTrans`. -/
theorem conjTrans_eq_inertConjTrans {n : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (M : Matrix (Fin n) (Fin n) E) :
    QuasiSplitForm.conjTrans σ M = InertCartanModulus.conjTrans σ.toRingHom M := by
  ext i j
  rfl

/-- Canonical upgrade of `σ : E ≃+* E` to an `E^σ`-algebra homomorphism. -/
def fixedSubringInvolution {E : Type*} [CommRing E] (σ : E ≃+* E) :
    E →ₐ[QuasiSplitForm.fixedSubring σ] E where
  toRingHom := σ.toRingHom
  commutes' c := (QuasiSplitForm.mem_fixedSubring σ c.1).mp c.2

/-- Underlying action of `fixedSubringInvolution σ` equals `σ`. -/
@[simp]
theorem fixedSubringInvolution_apply {E : Type*} [CommRing E] (σ : E ≃+* E) (x : E) :
    fixedSubringInvolution σ x = σ x := rfl

/-- `fixedSubringInvolution σ` is involutive whenever `σ` is involutive. -/
theorem involutive_fixedSubringInvolution {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : ∀ x, σ (σ x) = x) : Function.Involutive (fixedSubringInvolution σ) := hσ

/-- Agreement of `InertCartanModulus.skewTraceZero` and `QuasiSplitForm.traceZeroAddSubgroup`. -/
theorem skewTraceZero_eq_traceZeroAddSubgroup {E : Type*} [CommRing E] (σ : E ≃+* E) :
    (InertCartanModulus.skewTraceZero (QuasiSplitForm.fixedSubring σ)
      (fixedSubringInvolution σ)).toAddSubgroup = QuasiSplitForm.traceZeroAddSubgroup σ := by
  ext
  rfl

/-- Unipotent logarithm criterion: if `g ∈ quasiSplitUnitarySubgroup n σ hσ` has strictly
upper-triangular unipotent part `X = g.val - 1` with `(conjTrans σ X) * J_n * X = 0`, then `X`
belongs to `unitaryBorelUnipSubmodule`. -/
theorem sub_one_mem_unitaryBorelUnipSubmodule_of_sq_zero {n : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) {g : Matrix.GeneralLinearGroup (Fin n) E}
    (hg : g ∈ QuasiSplitForm.quasiSplitUnitarySubgroup n σ hσ)
    (hup : InertCartanModulus.IsStrictUpperTriangular (g.val - 1))
    (hsq : QuasiSplitForm.conjTrans σ (g.val - 1) *
      QuasiSplitForm.antidiagForm n E * (g.val - 1) = 0) :
    g.val - 1 ∈ InertCartanModulus.unitaryBorelUnipSubmodule
      (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ) := by
  rw [InertCartanModulus.mem_unitaryBorelUnipSubmodule]
  refine ⟨hup, ?_⟩
  let X : Matrix (Fin n) (Fin n) E := g.val - 1
  have hunit := (QuasiSplitForm.mem_quasiSplitUnitarySubgroup σ hσ g).mp hg
  rw [(add_sub_cancel 1 g.val).symm, QuasiSplitForm.conjTrans_add,
    QuasiSplitForm.conjTrans_one] at hunit
  have hexp : (1 + QuasiSplitForm.conjTrans σ X) * QuasiSplitForm.antidiagForm n E * (1 + X) =
      QuasiSplitForm.antidiagForm n E + (QuasiSplitForm.conjTrans σ X *
        QuasiSplitForm.antidiagForm n E + QuasiSplitForm.antidiagForm n E * X) +
      QuasiSplitForm.conjTrans σ X * QuasiSplitForm.antidiagForm n E * X := by noncomm_ring
  rw [hexp, hsq, add_zero] at hunit
  have hskew := add_left_cancel (hunit.trans (add_zero _).symm)
  rwa [conjTrans_eq_inertConjTrans, antidiagForm_eq_antiDiagMat] at hskew

private lemma single_sub_rev_mem_unitaryBorelUnip {n : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) {a b : Fin n}
    (hab : a.val < b.val) (hrev : (Fin.rev b).val < (Fin.rev a).val) (z : E) :
    Matrix.single a b z - Matrix.single (Fin.rev b) (Fin.rev a) (σ z) ∈
      InertCartanModulus.unitaryBorelUnipSubmodule
        (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ) := by
  rw [InertCartanModulus.mem_unitaryBorelUnipSubmodule]
  refine ⟨fun p q hpq ↦ ?_, ?_⟩
  · have hle : q.val ≤ p.val := hpq
    have hn1 : ¬ (a = p ∧ b = q) := by
      rintro ⟨rfl, rfl⟩
      omega
    have hn2 : ¬ (b.rev = p ∧ a.rev = q) := by
      rintro ⟨rfl, rfl⟩
      omega
    rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    simp only [hn1, hn2, ↓reduceIte, sub_zero]
  · rw [InertCartanModulus.isAntiDiagSkewHermitian_iff_entry]
    intro p q
    change (Matrix.single a b z p q - Matrix.single b.rev a.rev (σ z) p q) +
      σ (Matrix.single a b z q.rev p.rev - Matrix.single b.rev a.rev (σ z) q.rev p.rev) = 0
    have hs1 : σ (Matrix.single b.rev a.rev (σ z) q.rev p.rev) = Matrix.single a b z p q := by
      rw [Matrix.single_apply, Matrix.single_apply]
      by_cases h : a = p ∧ b = q
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, hσ z]
      · have hn : ¬ (b.rev = q.rev ∧ a.rev = p.rev) := fun ⟨h1, h2⟩ ↦
          h ⟨Fin.rev_inj.mp h2, Fin.rev_inj.mp h1⟩
        simp only [h, hn, ↓reduceIte, map_zero]
    have hs2 : σ (Matrix.single a b z q.rev p.rev) = Matrix.single b.rev a.rev (σ z) p q := by
      rw [Matrix.single_apply, Matrix.single_apply]
      by_cases h : b.rev = p ∧ a.rev = q
      · rcases h with ⟨rfl, rfl⟩
        simp only [Fin.rev_rev, and_self, ↓reduceIte]
      · have hn : ¬ (a = q.rev ∧ b = p.rev) := fun ⟨h1, h2⟩ ↦
          h ⟨h2 ▸ Fin.rev_rev p, h1 ▸ Fin.rev_rev q⟩
        simp only [h, hn, ↓reduceIte, map_zero]
    rw [map_sub, hs1, hs2]
    ring

/-- Short Levi root subgroup elements differentiate via `u - I_n` into `unitaryBorelUnipSubmodule`.
-/
theorem leviRootHom_sub_one_mem_unitaryBorelUnip {n : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (i j : Fin n)
    (hij : i.val < j.val) (hj : j.val < n / 2) (x : Multiplicative E) :
    (SplitTorusUnipotent.leviRootHom σ hσ i j hij hj x).val.val - 1 ∈
      InertCartanModulus.unitaryBorelUnipSubmodule
        (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ) := by
  have hX : (SplitTorusUnipotent.leviRootHom σ hσ i j hij hj x).val.val - 1 =
      Matrix.single i j (Multiplicative.toAdd x) -
        Matrix.single (Fin.rev j) (Fin.rev i) (σ (Multiplicative.toAdd x)) := by
    change 1 + Matrix.single i j _ - Matrix.single (Fin.rev j) (Fin.rev i) _ - 1 = _
    abel
  rw [hX]
  exact single_sub_rev_mem_unitaryBorelUnip σ hσ hij (Fin.rev_lt_rev.mpr hij) _

/-- Short Siegel root subgroup elements differentiate via `u - I_n` into
`unitaryBorelUnipSubmodule`. -/
theorem siegelRootHom_sub_one_mem_unitaryBorelUnip {n : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (i j : Fin n)
    (hij : i.val < j.val) (hj : j.val < n / 2) (x : Multiplicative E) :
    (SplitTorusUnipotent.siegelRootHom σ hσ i j hij hj x).val.val - 1 ∈
      InertCartanModulus.unitaryBorelUnipSubmodule
        (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ) := by
  have hX : (SplitTorusUnipotent.siegelRootHom σ hσ i j hij hj x).val.val - 1 =
      Matrix.single i (Fin.rev j) (Multiplicative.toAdd x) -
        Matrix.single (Fin.rev (Fin.rev j)) (Fin.rev i) (σ (Multiplicative.toAdd x)) := by
    rw [Fin.rev_rev]
    change 1 + Matrix.single i (Fin.rev j) _ - Matrix.single j (Fin.rev i) _ - 1 = _
    abel
  have hab : i.val < (Fin.rev j).val := by
    have hj_lt := j.isLt
    rw [Fin.val_rev]
    omega
  rw [hX]
  exact single_sub_rev_mem_unitaryBorelUnip σ hσ hab (Fin.rev_lt_rev.mpr hab) _

/-- Long antidiagonal root subgroup elements differentiate via `u - I_n` into
`unitaryBorelUnipSubmodule`. -/
theorem longRootHom_sub_one_mem_unitaryBorelUnip {n : ℕ} {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (i : Fin n) (hi : i.val < n / 2)
    (x : Multiplicative (QuasiSplitForm.traceZeroAddSubgroup σ)) :
    (SplitTorusUnipotent.longRootHom σ hσ i hi x).val.val - 1 ∈
      InertCartanModulus.unitaryBorelUnipSubmodule
        (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ) := by
  have _ := hσ 0
  let z := (Multiplicative.toAdd x).val
  have hz : z + σ z = 0 := (Multiplicative.toAdd x).prop
  have hX : (SplitTorusUnipotent.longRootHom σ hσ i hi x).val.val - 1 =
      Matrix.single i (Fin.rev i) z := by
    change 1 + Matrix.single i (Fin.rev i) z - 1 = _
    abel
  rw [hX, InertCartanModulus.mem_unitaryBorelUnipSubmodule]
  refine ⟨fun p q hpq ↦ ?_, ?_⟩
  · have hle : q.val ≤ p.val := hpq
    simp only [Matrix.single_apply]
    split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩
      have hi_lt := i.isLt
      rw [Fin.val_rev] at hle
      omega
    · rfl
  · rw [InertCartanModulus.isAntiDiagSkewHermitian_iff_entry]
    intro p q
    change Matrix.single i i.rev z p q + σ (Matrix.single i i.rev z q.rev p.rev) = 0
    rw [Matrix.single_apply, Matrix.single_apply]
    by_cases hp : i = p ∧ i.rev = q
    · rcases hp with ⟨rfl, rfl⟩
      simp only [Fin.rev_rev, and_self, ↓reduceIte]
      exact hz
    · have hn : ¬ (i = q.rev ∧ i.rev = p.rev) := fun ⟨h1, h2⟩ ↦
        hp ⟨Fin.rev_inj.mp h2, h1 ▸ Fin.rev_rev q⟩
      simp only [hp, hn, ↓reduceIte, map_zero, add_zero]

private lemma splitCartanEntry_lt {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    {i : Fin n} (hi : (i : ℕ) < n / 2) :
    InertCartanModulus.splitCartanEntry a i = a ⟨i.val, hi⟩ := by
  change (if h : (i : ℕ) < n / 2 then a ⟨i.val, h⟩
    else if h' : (Fin.rev i : ℕ) < n / 2 then (a ⟨(Fin.rev i).val, h'⟩)⁻¹ else 1) = a ⟨i.val, hi⟩
  simp only [hi, ↓reduceDIte]

private lemma splitCartanEntry_rev_lt {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    {i : Fin n} (hr : (Fin.rev i : ℕ) < n / 2) :
    InertCartanModulus.splitCartanEntry a i = (a ⟨(Fin.rev i).val, hr⟩)⁻¹ := by
  have hni : ¬ (i : ℕ) < n / 2 := by
    rw [Fin.val_rev] at hr
    omega
  change (if h : (i : ℕ) < n / 2 then a ⟨i.val, h⟩
    else if h' : (Fin.rev i : ℕ) < n / 2 then (a ⟨(Fin.rev i).val, h'⟩)⁻¹ else 1) = _
  simp only [hni, hr, ↓reduceDIte]

private lemma splitCartanEntry_mid {n : ℕ} {F : Type*} [CommRing F] (a : Fin (n / 2) → Fˣ)
    {i : Fin n} (h1 : ¬ (i : ℕ) < n / 2) (h2 : ¬ (Fin.rev i : ℕ) < n / 2) :
    InertCartanModulus.splitCartanEntry a i = 1 := by
  change (if h : (i : ℕ) < n / 2 then a ⟨i.val, h⟩
    else if h' : (Fin.rev i : ℕ) < n / 2 then (a ⟨(Fin.rev i).val, h'⟩)⁻¹ else 1) = 1
  simp only [h1, h2, ↓reduceDIte]

/-- `InertCartanModulus.splitCartanDiag n a` bundled in `GL_n(E)`. -/
def splitCartanGL (n : ℕ) {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (a : Fin (n / 2) → Fˣ) : Matrix.GeneralLinearGroup (Fin n) E where
  val := InertCartanModulus.splitCartanDiag n (E := E) a
  inv := InertCartanModulus.splitCartanDiag n (E := E) a⁻¹
  val_inv := InertCartanModulus.splitCartanDiag_mul_inv n a
  inv_val := by simpa only [inv_inv] using InertCartanModulus.splitCartanDiag_mul_inv n a⁻¹

/-- Underlying matrix of `splitCartanGL n a` is `InertCartanModulus.splitCartanDiag n a`. -/
@[simp]
theorem val_splitCartanGL (n : ℕ) {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (a : Fin (n / 2) → Fˣ) :
    (splitCartanGL n (E := E) a).val = InertCartanModulus.splitCartanDiag n (E := E) a := rfl

/-- Unified general-rank maximal `E^σ`-split Cartan torus homomorphism
`(Fin (n / 2) → (E^σ)ˣ) →* quasiSplitUnitarySubgroup n σ hσ`. -/
def splitCartanUnitaryHom (n : ℕ) {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) :
    (Fin (n / 2) → (QuasiSplitForm.fixedSubring σ)ˣ) →*
      QuasiSplitForm.quasiSplitUnitarySubgroup n σ hσ where
  toFun a := ⟨splitCartanGL n (E := E) a, by
    rw [QuasiSplitForm.mem_quasiSplitUnitarySubgroup]
    change QuasiSplitForm.conjTrans σ (InertCartanModulus.splitCartanDiag n (E := E) a) *
      QuasiSplitForm.antidiagForm n E * InertCartanModulus.splitCartanDiag n (E := E) a = _
    rw [conjTrans_eq_inertConjTrans, antidiagForm_eq_antiDiagMat]
    exact InertCartanModulus.splitCartanDiag_unitary n (fixedSubringInvolution σ) a⟩
  map_one' := Subtype.ext <| Units.ext <| by
    ext i j
    by_cases hij : i = j
    · subst hij
      change Matrix.diagonal (fun k ↦ algebraMap (QuasiSplitForm.fixedSubring σ) E
        (InertCartanModulus.splitCartanEntry
          (1 : Fin (n / 2) → (QuasiSplitForm.fixedSubring σ)ˣ) k :
          QuasiSplitForm.fixedSubring σ)) i i = (1 : Matrix (Fin n) (Fin n) E) i i
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hent : InertCartanModulus.splitCartanEntry
          (1 : Fin (n / 2) → (QuasiSplitForm.fixedSubring σ)ˣ) i = 1 := by
        by_cases h1 : (i : ℕ) < n / 2
        · exact splitCartanEntry_lt 1 h1
        · by_cases h2 : (Fin.rev i : ℕ) < n / 2
          · exact (splitCartanEntry_rev_lt 1 h2).trans inv_one
          · exact splitCartanEntry_mid 1 h1 h2
      rw [hent, Units.val_one, map_one]
    · change Matrix.diagonal _ i j = (1 : Matrix (Fin n) (Fin n) E) i j
      rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  map_mul' a b := Subtype.ext <| Units.ext <| by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hent : InertCartanModulus.splitCartanEntry (a * b) i =
        InertCartanModulus.splitCartanEntry a i * InertCartanModulus.splitCartanEntry b i := by
      by_cases h1 : (i : ℕ) < n / 2
      · rw [splitCartanEntry_lt _ h1, splitCartanEntry_lt _ h1, splitCartanEntry_lt _ h1]
        rfl
      · by_cases h2 : (Fin.rev i : ℕ) < n / 2
        · rw [splitCartanEntry_rev_lt _ h2, splitCartanEntry_rev_lt _ h2,
            splitCartanEntry_rev_lt _ h2]
          exact mul_inv _ _
        · rw [splitCartanEntry_mid _ h1 h2, splitCartanEntry_mid _ h1 h2,
            splitCartanEntry_mid _ h1 h2, mul_one]
    rw [hent, Units.val_mul, map_mul]

/-- Underlying matrix of `splitCartanUnitaryHom` is `InertCartanModulus.splitCartanDiag`. -/
@[simp]
theorem val_splitCartanUnitaryHom (n : ℕ) {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin (n / 2) → (QuasiSplitForm.fixedSubring σ)ˣ) :
    (splitCartanUnitaryHom n σ hσ a).val.val =
      InertCartanModulus.splitCartanDiag n (E := E) a := rfl

/-- In even rank `n = 2 * r`, `splitCartanUnitaryHom` coincides with `evenSplitTorusHom`. -/
theorem splitCartanUnitaryHom_even_eq (r : ℕ) {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (a : Fin r → (QuasiSplitForm.fixedSubring σ)ˣ) :
    splitCartanUnitaryHom (2 * r) σ hσ (fun k ↦ a ⟨k.val, by omega⟩) =
      SplitTorusUnipotent.evenSplitTorusHom r σ hσ a := by
  apply Subtype.ext
  apply Units.ext
  rw [val_splitCartanUnitaryHom, SplitTorusUnipotent.evenSplitTorusHom_apply,
    SplitTorusUnipotent.val_evenTorusHom, SplitTorusUnipotent.val_diagonalGL]
  ext i j
  by_cases hij : i = j
  · subst hij
    change Matrix.diagonal (fun m ↦ algebraMap (QuasiSplitForm.fixedSubring σ) E
        (InertCartanModulus.splitCartanEntry (fun k : Fin ((2 * r) / 2) ↦
          a ⟨k.val, by omega⟩) m : QuasiSplitForm.fixedSubring σ)) i i =
      Matrix.diagonal (fun m ↦ (SplitTorusUnipotent.evenTorusDiagUnits r σ _ m : E)) i i
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hi : i.val < r
    · have hi2 : (i : ℕ) < (2 * r) / 2 := by omega
      rw [splitCartanEntry_lt _ hi2, SplitTorusUnipotent.evenTorusDiagUnits_lt _ _ i hi]
      rfl
    · have hrev_lt : (Fin.rev i).val < r := SplitTorusUnipotent.rev_val_lt_of_not_lt_even hi
      have hrev2 : (Fin.rev i : ℕ) < (2 * r) / 2 := by omega
      let k : Fin (2 * r) := ⟨(Fin.rev i).val, by omega⟩
      let idx : Fin r := ⟨k.val, hrev_lt⟩
      have hi_rev : i = Fin.rev k := (Fin.rev_rev i).symm
      have hrhs : (SplitTorusUnipotent.evenTorusDiagUnits r σ
          (fun m ↦ Units.map (QuasiSplitForm.fixedSubring σ).subtype.toMonoidHom (a m)) i : E) =
          σ (((a idx)⁻¹ : (QuasiSplitForm.fixedSubring σ)ˣ) : E) := by
        rw [hi_rev, SplitTorusUnipotent.evenTorusDiagUnits_rev_of_lt _ _ k hrev_lt,
          QuasiSplitForm.coe_inv_unitConj]
        rfl
      rw [splitCartanEntry_rev_lt _ hrev2, hrhs]
      exact (((a idx)⁻¹).val.prop).symm
  · change Matrix.diagonal _ i j = Matrix.diagonal _ i j
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]

/-- In odd rank `n = 2 * r + 1`, `splitCartanUnitaryHom` coincides with `oddSplitTorusHom`. -/
theorem splitCartanUnitaryHom_odd_eq (r : ℕ) {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (a : Fin r → (QuasiSplitForm.fixedSubring σ)ˣ) :
    splitCartanUnitaryHom (2 * r + 1) σ hσ (fun k ↦ a ⟨k.val, by omega⟩) =
      SplitTorusUnipotent.oddSplitTorusHom r σ hσ a := by
  apply Subtype.ext
  apply Units.ext
  have hodd : (SplitTorusUnipotent.oddSplitTorusHom r σ hσ a).val =
      SplitTorusUnipotent.diagonalGL (SplitTorusUnipotent.oddTorusDiagUnits r σ
        (fun k ↦ Units.map (QuasiSplitForm.fixedSubring σ).subtype.toMonoidHom (a k), 1)) := rfl
  rw [val_splitCartanUnitaryHom, hodd, SplitTorusUnipotent.val_diagonalGL]
  ext i j
  by_cases hij : i = j
  · subst hij
    change Matrix.diagonal (fun m ↦ algebraMap (QuasiSplitForm.fixedSubring σ) E
        (InertCartanModulus.splitCartanEntry (fun k : Fin ((2 * r + 1) / 2) ↦
          a ⟨k.val, by omega⟩) m : QuasiSplitForm.fixedSubring σ)) i i =
      Matrix.diagonal (fun m ↦ (SplitTorusUnipotent.oddTorusDiagUnits r σ _ m : E)) i i
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rcases lt_trichotomy i.val r with hlt | heq | hgt
    · have hi2 : (i : ℕ) < (2 * r + 1) / 2 := by omega
      rw [splitCartanEntry_lt _ hi2, SplitTorusUnipotent.oddTorusDiagUnits_lt _ _ i hlt]
      rfl
    · have hi_eq : i = ⟨r, by omega⟩ := Fin.ext heq
      have hn1 : ¬ ((⟨r, by omega⟩ : Fin (2 * r + 1)) : ℕ) < (2 * r + 1) / 2 := by
        change ¬ r < (2 * r + 1) / 2
        omega
      have hn2 : ¬ (Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) : ℕ) < (2 * r + 1) / 2 := by
        rw [Fin.val_rev]
        change ¬ 2 * r + 1 - (r + 1) < (2 * r + 1) / 2
        omega
      rw [hi_eq, splitCartanEntry_mid _ hn1 hn2, SplitTorusUnipotent.oddTorusDiagUnits_mid,
        Units.val_one, map_one]
      rfl
    · have hrev_lt : (Fin.rev i).val < r := SplitTorusUnipotent.rev_val_lt_of_gt_odd hgt
      have hrev2 : (Fin.rev i : ℕ) < (2 * r + 1) / 2 := by omega
      let k : Fin (2 * r + 1) := ⟨(Fin.rev i).val, by omega⟩
      let idx : Fin r := ⟨k.val, hrev_lt⟩
      have hi_rev : i = Fin.rev k := (Fin.rev_rev i).symm
      have hrhs : (SplitTorusUnipotent.oddTorusDiagUnits r σ
          (fun m ↦ Units.map (QuasiSplitForm.fixedSubring σ).subtype.toMonoidHom (a m), 1) i : E) =
          σ (((a idx)⁻¹ : (QuasiSplitForm.fixedSubring σ)ˣ) : E) := by
        rw [hi_rev, SplitTorusUnipotent.oddTorusDiagUnits_rev_of_lt _ _ k hrev_lt,
          QuasiSplitForm.coe_inv_unitConj]
        rfl
      rw [splitCartanEntry_rev_lt _ hrev2, hrhs]
      exact (((a idx)⁻¹).val.prop).symm
  · change Matrix.diagonal _ i j = Matrix.diagonal _ i j
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]

/-- Conjugation by `splitCartanUnitaryHom n σ hσ a` stabilizes `unitaryBorelUnipSubmodule`. -/
theorem conj_splitCartanUnitaryHom_mem_unitaryBorelUnip (n : ℕ) {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (a : Fin (n / 2) → (QuasiSplitForm.fixedSubring σ)ˣ) {X : Matrix (Fin n) (Fin n) E}
    (hX : X ∈ InertCartanModulus.unitaryBorelUnipSubmodule
      (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ)) :
    (splitCartanUnitaryHom n σ hσ a).val.val * X *
      ((splitCartanUnitaryHom n σ hσ a)⁻¹).val.val ∈
      InertCartanModulus.unitaryBorelUnipSubmodule
        (QuasiSplitForm.fixedSubring σ) n (fixedSubringInvolution σ) := by
  rw [InertCartanModulus.mem_unitaryBorelUnipSubmodule] at hX ⊢
  rw [← map_inv, val_splitCartanUnitaryHom, val_splitCartanUnitaryHom]
  have hent_inv : ∀ i : Fin n,
      InertCartanModulus.splitCartanEntry a⁻¹ i = (InertCartanModulus.splitCartanEntry a i)⁻¹ :=
    fun i ↦ by
      by_cases h1 : (i : ℕ) < n / 2
      · rw [splitCartanEntry_lt _ h1, splitCartanEntry_lt _ h1]
        rfl
      · by_cases h2 : (Fin.rev i : ℕ) < n / 2
        · rw [splitCartanEntry_rev_lt _ h2, splitCartanEntry_rev_lt _ h2]
          rfl
        · rw [splitCartanEntry_mid _ h1 h2, splitCartanEntry_mid _ h1 h2, inv_one]
  have hent_rev : ∀ i : Fin n,
      InertCartanModulus.splitCartanEntry a (Fin.rev i) =
        (InertCartanModulus.splitCartanEntry a i)⁻¹ := fun i ↦ by
    by_cases h1 : (i : ℕ) < n / 2
    · have hrr : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using h1
      rw [splitCartanEntry_rev_lt _ hrr, splitCartanEntry_lt _ h1]
      congr 2
      ext
      simp
    · by_cases h2 : (Fin.rev i : ℕ) < n / 2
      · rw [splitCartanEntry_lt _ h2, splitCartanEntry_rev_lt _ h2, inv_inv]
      · have hrr : ¬ (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using h1
        rw [splitCartanEntry_mid _ h2 hrr, splitCartanEntry_mid _ h1 h2, inv_one]
  have had_entry : ∀ i j : Fin n,
      (InertCartanModulus.splitCartanDiag n (E := E) a * X *
        InertCartanModulus.splitCartanDiag n (E := E) a⁻¹) i j =
        algebraMap (QuasiSplitForm.fixedSubring σ) E
          ((InertCartanModulus.splitCartanEntry a i *
            (InertCartanModulus.splitCartanEntry a j)⁻¹ :
              (QuasiSplitForm.fixedSubring σ)ˣ) : QuasiSplitForm.fixedSubring σ) * X i j :=
    fun i j ↦ by
      let d1 : Matrix (Fin n) (Fin n) E := Matrix.diagonal fun k ↦
        algebraMap (QuasiSplitForm.fixedSubring σ) E
          (InertCartanModulus.splitCartanEntry a k : QuasiSplitForm.fixedSubring σ)
      let d2 : Matrix (Fin n) (Fin n) E := Matrix.diagonal fun k ↦
        algebraMap (QuasiSplitForm.fixedSubring σ) E
          (InertCartanModulus.splitCartanEntry a⁻¹ k : QuasiSplitForm.fixedSubring σ)
      change (d1 * X * d2) i j = _
      dsimp only [d1, d2]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hent_inv, Units.val_mul, map_mul]
      ring
  refine ⟨fun i j hij ↦ by rw [had_entry, hX.1 i j hij, mul_zero], ?_⟩
  rw [InertCartanModulus.isAntiDiagSkewHermitian_iff_entry]
  intro i j
  have hskew := (InertCartanModulus.isAntiDiagSkewHermitian_iff_entry
    (fixedSubringInvolution σ).toRingHom X).mp hX.2 i j
  change (InertCartanModulus.splitCartanDiag n (E := E) a * X *
      InertCartanModulus.splitCartanDiag n (E := E) a⁻¹) i j +
    σ ((InertCartanModulus.splitCartanDiag n (E := E) a * X *
      InertCartanModulus.splitCartanDiag n (E := E) a⁻¹) (Fin.rev j) (Fin.rev i)) = 0
  let c : QuasiSplitForm.fixedSubring σ :=
    ((InertCartanModulus.splitCartanEntry a i *
      (InertCartanModulus.splitCartanEntry a j)⁻¹ :
        (QuasiSplitForm.fixedSubring σ)ˣ) : QuasiSplitForm.fixedSubring σ)
  have hc_fix : σ (algebraMap (QuasiSplitForm.fixedSubring σ) E c) =
      algebraMap (QuasiSplitForm.fixedSubring σ) E c := c.prop
  rw [had_entry, had_entry, hent_rev j, hent_rev i, inv_inv,
    mul_comm (InertCartanModulus.splitCartanEntry a j)⁻¹ _, map_mul, hc_fix, ← mul_add]
  change algebraMap (QuasiSplitForm.fixedSubring σ) E c *
    (X i j + (fixedSubringInvolution σ).toRingHom (X (Fin.rev j) (Fin.rev i))) = 0
  rw [hskew, mul_zero]

/-- Unramified cocharacter evaluation `Multiplicative (Fin (n / 2) → ℤ) →* U_J(n, E, σ)` attached
to an inert uniformizer `ϖ ∈ (E^σ)ˣ`. -/
def splitCartanCocharHom (n : ℕ) {E : Type*} [CommRing E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (ϖ : (QuasiSplitForm.fixedSubring σ)ˣ) :
    Multiplicative (Fin (n / 2) → ℤ) →* QuasiSplitForm.quasiSplitUnitarySubgroup n σ hσ :=
  (splitCartanUnitaryHom n σ hσ).comp
    { toFun := fun m k ↦ ϖ ^ (Multiplicative.toAdd m k)
      map_one' := funext fun _ ↦ zpow_zero ϖ
      map_mul' := fun x y ↦ funext fun k ↦ zpow_add ϖ (Multiplicative.toAdd x k)
        (Multiplicative.toAdd y k) }

/-- **Borelian Root-Multiplicity and Inert Half-Modulus Synthesis**: the Borelian Lie algebra has
$E^\sigma$-basis cardinality $n(n - 1)/2$, and for every cocharacter $\lambda$ and $q \in R^\times$,
$\delta_{B_{U(n)}}^{1/2}(\lambda) = q^{\sum_k (n - 1 - 2k)\lambda_k}$ squares to
$\delta_{B_{\mathrm{GL}_n(E_v)}}^{1/2}(\mathrm{BC}(\lambda))$. -/
theorem inertHalfModulus_borel_synthesis (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ)
    (lam : Fin (n / 2) → ℤ) :
    Fintype.card ((InertCartanModulus.upperAboveAntiDiag n × Fin 2) ⊕
        (Fin (n / 2) × Fin 1)) = n * (n - 1) / 2 ∧
      (∑ k : Fin (n / 2), (4 * (n / 2 - 1 - (k : ℕ)) + 2 * (n % 2) + 1)) =
        n * (n - 1) / 2 ∧
      InertCartanModulus.borelRootWeightSum n lam =
        2 * InertCartanModulus.inertHalfModulusExp n lam ∧
      InertCartanModulus.inertHalfModulusHom n q (Multiplicative.ofAdd lam) =
        q ^ InertCartanModulus.inertHalfModulusExp n lam ∧
      (InertCartanModulus.inertHalfModulusHom n q (Multiplicative.ofAdd lam)) ^ 2 =
        InertCartanModulus.glInertHalfModulusHom n q
          (Multiplicative.ofAdd (InertCartanModulus.baseChangeCochar n lam)) := by
  have hsq := InertCartanModulus.inertHalfModulus_gl_baseChange_sq n q lam
  refine ⟨InertCartanModulus.card_borelUnipBasisIdx n,
    InertCartanModulus.borelUnip_row_dim_sum n, ?_,
    InertCartanModulus.inertHalfModulusHom_ofAdd_eq_zpow n q lam, ?_⟩
  · rw [InertCartanModulus.borelRootWeightSum_eq_inertModulusExp,
      ← InertCartanModulus.two_mul_inertHalfModulusExp]
  · rw [← hsq.2, hsq.1]

/-- Concrete Gaussian-integer / rational witness combining `SplitTorusUnipotent.gaussUnitary2Long`
with `unitaryBorelUnipSubmodule` and `inertHalfModulusHom` at $q = 3$. -/
theorem gaussUnitary2_borel_modulus_witness :
    (SplitTorusUnipotent.gaussUnitary2Long 1).val.val - 1 ∈
        InertCartanModulus.unitaryBorelUnipSubmodule
          (QuasiSplitForm.fixedSubring QuasiSplitForm.gaussConj) 2
          (fixedSubringInvolution QuasiSplitForm.gaussConj) ∧
      ((SplitTorusUnipotent.gaussUnitary2Long 1).val.val - 1) 0 1 ≠ 0 ∧
      ((InertCartanModulus.inertHalfModulusHom 2 SatakeBaseChange.threeUnitQ
        (Multiplicative.ofAdd ![2]) : ℚˣ) : ℚ) = 9 := by
  refine ⟨longRootHom_sub_one_mem_unitaryBorelUnip QuasiSplitForm.gaussConj
    QuasiSplitForm.gaussConj_involutive (0 : Fin 2) (by decide) _, ?_, ?_⟩
  · have hne := SplitTorusUnipotent.gaussUnitary2Long_offDiag_ne_zero (k := 1) (by decide)
    have h01 : (1 : Matrix (Fin 2) (Fin 2) (Zsqrtd (-1))) 0 1 = 0 := by decide
    rwa [Matrix.sub_apply, h01, sub_zero]
  · rw [InertCartanModulus.inertHalfModulusHom_ofAdd_eq_zpow,
      InertCartanModulus.inertHalfModulusExp_two]
    change (((SatakeBaseChange.threeUnitQ) ^ (2 : ℤ) : ℚˣ) : ℚ) = 9
    rw [zpow_two, Units.val_mul]
    change (3 : ℚ) * 3 = 9
    norm_num

end BorelianModulusSynthesis

/-! ### 2. Weyl-Invariant Bridge and Full Unramified Unitary Satake Isomorphism (Cartier 1979) -/

section CartierSatakeIsomorphism

/-- Canonical $R$-algebra isomorphism identifying `RelativeWeylInvariant.TorusLaurent r R` with
`AddMonoidAlgebra R (Fin r → ℤ)`. -/
noncomputable def torusLaurentAddEquiv (r : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.TorusLaurent r R ≃ₐ[R] AddMonoidAlgebra R (Fin r → ℤ) :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.lift R (AddMonoidAlgebra R (Fin r → ℤ)) (Multiplicative (Fin r → ℤ))
      { toFun := fun m ↦ AddMonoidAlgebra.single (Multiplicative.toAdd m) 1
        map_one' := rfl
        map_mul' := fun x y ↦ by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
          exact congrArg (AddMonoidAlgebra.single · 1) (toAdd_mul x y) })
    (AddMonoidAlgebra.lift R (RelativeWeylInvariant.TorusLaurent r R) (Fin r → ℤ)
      { toFun := fun n ↦ MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd n)) 1
        map_one' := rfl
        map_mul' := fun x y ↦ by
          rw [MonoidAlgebra.single_mul_single, mul_one]
          exact congrArg (MonoidAlgebra.single · 1)
            (ofAdd_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)) })
    (AddMonoidAlgebra.algHom_ext
      (fun z ↦ by
        rw [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul]
        change MonoidAlgebra.lift R (AddMonoidAlgebra R (Fin r → ℤ)) _ _
          (MonoidAlgebra.single _ 1) = _
        rw [MonoidAlgebra.lift_single, one_smul]
        rfl)
      (AlgHom.ext fun c ↦ (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm))
    (MonoidAlgebra.algHom_ext
      (fun m ↦ by
        rw [AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul]
        change AddMonoidAlgebra.lift R (RelativeWeylInvariant.TorusLaurent r R) (Fin r → ℤ) _
          (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        exact congrArg (MonoidAlgebra.single · 1) (ofAdd_toAdd m))
      (AlgHom.ext fun c ↦ (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm))

/-- Coefficient formula for `torusLaurentAddEquiv r R`. -/
@[simp]
theorem coeff_torusLaurentAddEquiv (r : ℕ) (R : Type*) [CommRing R]
    (f : RelativeWeylInvariant.TorusLaurent r R) (μ : Fin r → ℤ) :
    (torusLaurentAddEquiv r R f).coeff μ = f.coeff (Multiplicative.ofAdd μ) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single m c =>
    have hsingle : torusLaurentAddEquiv r R (MonoidAlgebra.single m c) =
        AddMonoidAlgebra.single (Multiplicative.toAdd m) c := by
      change MonoidAlgebra.lift R _ _ _ (MonoidAlgebra.single m c) = _
      rw [MonoidAlgebra.lift_single]
      change c • AddMonoidAlgebra.single (Multiplicative.toAdd m) 1 = _
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, AddMonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have heq : (Multiplicative.toAdd m = μ) ↔ (m = Multiplicative.ofAdd μ) :=
      ⟨fun h ↦ h ▸ (ofAdd_toAdd m).symm, fun h ↦ h ▸ toAdd_ofAdd μ⟩
    simp only [heq]

/-- Coefficient formula for `(torusLaurentAddEquiv r R).symm`. -/
@[simp]
theorem coeff_torusLaurentAddEquiv_symm (r : ℕ) (R : Type*) [CommRing R]
    (g : AddMonoidAlgebra R (Fin r → ℤ)) (m : Multiplicative (Fin r → ℤ)) :
    ((torusLaurentAddEquiv r R).symm g).coeff m = g.coeff (Multiplicative.toAdd m) := by
  have h := coeff_torusLaurentAddEquiv r R ((torusLaurentAddEquiv r R).symm g)
    (Multiplicative.toAdd m)
  rw [AlgEquiv.apply_symm_apply, ofAdd_toAdd] at h
  exact h.symm

/-- Intertwining of the hyperoctahedral Weyl actions across `torusLaurentAddEquiv`. -/
theorem torusLaurentAddEquiv_weylAlgEquiv {r : ℕ} (R : Type*) [CommRing R]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r)
    (f : RelativeWeylInvariant.TorusLaurent r R) :
    torusLaurentAddEquiv r R (RelativeWeylInvariant.weylAlgEquiv w f) =
      DominantSatakeBasis.weylAlgEquiv R w.perm (fun k ↦ w.signs (w.perm k))
        (torusLaurentAddEquiv r R f) := by
  ext μ
  rw [coeff_torusLaurentAddEquiv, RelativeWeylInvariant.coeff_weylAlgEquiv]
  have hrhs : (DominantSatakeBasis.weylAlgEquiv R w.perm (fun k ↦ w.signs (w.perm k))
      (torusLaurentAddEquiv r R f)).coeff μ =
      (torusLaurentAddEquiv r R f).coeff
        ((DominantSatakeBasis.signedPermAddEquiv w.perm (fun k ↦ w.signs (w.perm k))).symm μ) :=
    AddMonoidAlgebra.coeff_domCongr _ _ _
  rw [hrhs, coeff_torusLaurentAddEquiv]
  congr 2

/-- `torusLaurentAddEquiv r R` restricts bijectively to $W_0(r)$-invariants. -/
@[simp]
theorem torusLaurentAddEquiv_mem_weylInvariant_iff (r : ℕ) (R : Type*) [CommRing R]
    (f : RelativeWeylInvariant.TorusLaurent r R) :
    torusLaurentAddEquiv r R f ∈ DominantSatakeBasis.weylInvariantSubalgebra R r ↔
      f ∈ RelativeWeylInvariant.weylInvariantSubalgebra r R := by
  rw [RelativeWeylInvariant.mem_weylInvariantSubalgebra]
  refine ⟨fun h w ↦ (torusLaurentAddEquiv r R).injective ?_, fun hf σ ε ↦ ?_⟩
  · rw [torusLaurentAddEquiv_weylAlgEquiv]
    exact h w.perm (fun k ↦ w.signs (w.perm k))
  · let w : RelativeWeylInvariant.HyperoctahedralWeyl r := ⟨σ, fun k ↦ ε (σ⁻¹ k)⟩
    have hε : (fun k ↦ w.signs (w.perm k)) = ε := funext fun k ↦ congrArg ε (σ.symm_apply_apply k)
    change DominantSatakeBasis.weylAlgEquiv R w.perm ε (torusLaurentAddEquiv r R f) = _
    rw [← hε, ← torusLaurentAddEquiv_weylAlgEquiv R w f, hf w]

/-- Canonical $R$-algebra isomorphism bridging `RelativeWeylInvariant.weylInvariantSubalgebra`
and `DominantSatakeBasis.weylInvariantSubalgebra`. -/
noncomputable def weylInvariantBridgeEquiv (r : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.weylInvariantSubalgebra r R ≃ₐ[R]
      DominantSatakeBasis.weylInvariantSubalgebra R r where
  toFun x := ⟨torusLaurentAddEquiv r R x.1,
    (torusLaurentAddEquiv_mem_weylInvariant_iff r R x.1).mpr x.2⟩
  invFun y := ⟨(torusLaurentAddEquiv r R).symm y.1, by
    rw [← torusLaurentAddEquiv_mem_weylInvariant_iff r R, AlgEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext ((torusLaurentAddEquiv r R).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((torusLaurentAddEquiv r R).apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul (torusLaurentAddEquiv r R) x₁.1 x₂.1)
  map_add' x₁ x₂ := Subtype.ext (map_add (torusLaurentAddEquiv r R) x₁.1 x₂.1)
  commutes' c := Subtype.ext ((torusLaurentAddEquiv r R).commutes c)

/-- Underlying value of `weylInvariantBridgeEquiv r R x` equals `torusLaurentAddEquiv r R x.1`. -/
@[simp]
theorem coe_weylInvariantBridgeEquiv (r : ℕ) (R : Type*) [CommRing R]
    (x : RelativeWeylInvariant.weylInvariantSubalgebra r R) :
    (weylInvariantBridgeEquiv r R x).1 = torusLaurentAddEquiv r R x.1 := rfl

/-- `(weylInvariantBridgeEquiv r R).symm` sends `DominantSatakeBasis.orbitBasisElem R μ` to
`RelativeWeylInvariant.orbitSum μ.1`. -/
theorem coe_weylInvariantBridgeEquiv_symm_orbitBasisElem (r : ℕ) (R : Type*) [CommRing R]
    (μ : DominantSatakeBasis.DomCochar r) :
    ((weylInvariantBridgeEquiv r R).symm (DominantSatakeBasis.orbitBasisElem R μ)).1 =
      RelativeWeylInvariant.orbitSum μ.1 := by
  ext m
  let ν : Fin r → ℤ := Multiplicative.toAdd m
  have hm : m = Multiplicative.ofAdd ν := (ofAdd_toAdd m).symm
  rw [hm]
  change ((torusLaurentAddEquiv r R).symm (DominantSatakeBasis.orbitBasisElem R μ).1).coeff
      (Multiplicative.ofAdd ν) =
    (RelativeWeylInvariant.orbitSum μ.1 : RelativeWeylInvariant.TorusLaurent r R).coeff
      (Multiplicative.ofAdd ν)
  rw [coeff_torusLaurentAddEquiv_symm, toAdd_ofAdd, DominantSatakeBasis.coeff_orbitBasisElem,
    RelativeWeylInvariant.coeff_orbitSum]
  have hrep_eq : (DominantSatakeBasis.dominantRep ν).1 = RelativeWeylInvariant.dominantRep ν := rfl
  have horb_iff : ν ∈ RelativeWeylInvariant.weylOrbitFinset μ.1 ↔
      DominantSatakeBasis.dominantRep ν = μ := by
    rw [RelativeWeylInvariant.mem_weylOrbitFinset]
    refine ⟨fun ⟨w, hw⟩ ↦ Subtype.ext ?_, fun h ↦ ⟨(RelativeWeylInvariant.dominantWeyl ν)⁻¹, ?_⟩⟩
    · rw [hrep_eq, ← hw, RelativeWeylInvariant.dominantRep_smul,
        RelativeWeylInvariant.dominantRep_eq_self_of_isDominantCochar μ.2]
    · have h1 : RelativeWeylInvariant.dominantRep ν = μ.1 := by rw [← hrep_eq, h]
      rw [inv_smul_eq_iff, eq_comm, ← h1]
      exact RelativeWeylInvariant.dominantWeyl_smul ν
  simp only [horb_iff]

section GeneralIwasawaSatake

variable {G : Type*} [Group G] {K M N : Subgroup G} {R : Type*} [CommRing R]

/-- Unramified half-modulus character `M →* Rˣ` pulled back from `inertHalfModulusHom n q` along
`e_M : M ⧸ leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ)`. -/
def unramifiedHalfModulus [(ConstantTermHom.leviCompact K M).Normal] (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ)) : M →* Rˣ :=
  (InertCartanModulus.inertHalfModulusHom n q).comp
    (e_M.toMonoidHom.comp (QuotientGroup.mk' (ConstantTermHom.leviCompact K M)))

/-- `unramifiedHalfModulus` is trivial (`= 1`) on `leviCompact K M`. -/
theorem unramifiedHalfModulus_eq_one_of_mem_leviCompact
    [(ConstantTermHom.leviCompact K M).Normal] (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    {m : M} (hm : m ∈ ConstantTermHom.leviCompact K M) :
    unramifiedHalfModulus n q e_M m = 1 := by
  change InertCartanModulus.inertHalfModulusHom n q (e_M (QuotientGroup.mk m)) = 1
  rw [(QuotientGroup.eq_one_iff m).mpr hm, map_one, map_one]

/-- Normalized unramified unitary Satake $R$-algebra homomorphism
`SphericalHecke G K R →ₐ[R] TorusLaurent (n / 2) R`. -/
noncomputable def unitaryTorusSatakeHom [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ)) :
    SphericalHeckeAlgebra.SphericalHecke G K R →ₐ[R]
      RelativeWeylInvariant.TorusLaurent (n / 2) R :=
  (MonoidAlgebra.domCongr R R e_M).toAlgHom.comp
    (ConstantTermHom.torusSatakeAlgHom hnorm hdecomp hinter
      (unramifiedHalfModulus n q e_M)
      (fun _ hm ↦ unramifiedHalfModulus_eq_one_of_mem_leviCompact n q e_M hm))

/-- If a Cartan double-coset $R$-basis `T` maps into `weylInvariantSubalgebra (n / 2) R` under
`unitaryTorusSatakeHom`, then every element of `SphericalHecke G K R` maps into
`weylInvariantSubalgebra (n / 2) R`. -/
theorem unitaryTorusSatakeHom_mem_weylInvariant_of_basis
    [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (f : SphericalHeckeAlgebra.SphericalHecke G K R) :
    unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M f ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R := by
  let S := unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M
  let W := (RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R).toSubmodule
  have hmem_top : f ∈ Submodule.span R (Set.range T) := by
    rw [T.span_eq]
    trivial
  change S f ∈ W
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_top
  · rintro _ ⟨μ, rfl⟩
    exact hW μ
  · rw [map_zero]
    exact W.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact W.add_mem ha hb
  · intro c a _ ha
    rw [AlgHom.map_smul_of_tower]
    exact W.smul_mem c ha

/-- **Cartier's Unramified Unitary Satake Isomorphism (Weyl-Invariant Form, Cartier 1979 Thm 4.1)**:
whenever a Cartan double-coset $R$-basis `T` maps under `unitaryTorusSatakeHom` into
`weylInvariantSubalgebra (n / 2) R` as an `IsSatakeTriangular n q` family, `unitaryTorusSatakeHom`
lifts to an explicit $R$-algebra isomorphism onto `weylInvariantSubalgebra (n / 2) R`. -/
noncomputable def unitarySatakeWeylAlgEquiv [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (htri : DominantSatakeBasis.IsSatakeTriangular n q
      (fun μ ↦ weylInvariantBridgeEquiv (n / 2) R
        ⟨unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ), hW μ⟩)) :
    SphericalHeckeAlgebra.SphericalHecke G K R ≃ₐ[R]
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R := by
  let S_hom := (unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M).codRestrict
    (RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (unitaryTorusSatakeHom_mem_weylInvariant_of_basis hnorm hdecomp hinter n q e_M T hW)
  let L_equiv : SphericalHeckeAlgebra.SphericalHecke G K R ≃ₗ[R]
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R :=
    (T.repr.trans (DominantSatakeBasis.satakeTriangularLinearEquiv htri)).trans
      (weylInvariantBridgeEquiv (n / 2) R).symm.toLinearEquiv
  have hagree : S_hom.toLinearMap = L_equiv.toLinearMap := T.ext fun μ ↦ by
    change S_hom (T μ) = (weylInvariantBridgeEquiv (n / 2) R).symm
      (DominantSatakeBasis.satakeTriangularLinearEquiv htri (T.repr (T μ)))
    rw [Module.Basis.repr_self]
    have hlin : DominantSatakeBasis.satakeTriangularLinearEquiv htri (Finsupp.single μ 1) =
        DominantSatakeBasis.satakeTriangularBasis htri μ := by
      change (DominantSatakeBasis.satakeTriangularBasis htri).repr.symm (Finsupp.single μ 1) = _
      rw [Module.Basis.repr_symm_single, one_smul]
    rw [hlin, DominantSatakeBasis.satakeTriangularBasis_apply, AlgEquiv.symm_apply_apply]
    rfl
  have hfun : (S_hom : SphericalHeckeAlgebra.SphericalHecke G K R →
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R) = L_equiv :=
    congrArg DFunLike.coe hagree
  exact AlgEquiv.ofBijective S_hom (hfun ▸ L_equiv.bijective)

/-- **Cartier–Chevalley Unramified Unitary Satake Polynomial Isomorphism**: composing
`unitarySatakeWeylAlgEquiv` with `(chevalleySatakeEquiv (n / 2) R).symm` identifies
`SphericalHecke G K R` as an $R$-algebra with `MvPolynomial (Fin (n / 2)) R`. -/
noncomputable def unitarySatakePolyAlgEquiv [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (htri : DominantSatakeBasis.IsSatakeTriangular n q
      (fun μ ↦ weylInvariantBridgeEquiv (n / 2) R
        ⟨unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ), hW μ⟩)) :
    SphericalHeckeAlgebra.SphericalHecke G K R ≃ₐ[R] MvPolynomial (Fin (n / 2)) R :=
  (unitarySatakeWeylAlgEquiv hnorm hdecomp hinter n q e_M T hW htri).trans
    (RelativeWeylInvariant.chevalleySatakeEquiv (n / 2) R).symm

/-- Commutativity of `SphericalHecke G K R` deduced from `unitarySatakePolyAlgEquiv`. -/
theorem mul_comm_of_unitarySatakeTriangular [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (htri : DominantSatakeBasis.IsSatakeTriangular n q
      (fun μ ↦ weylInvariantBridgeEquiv (n / 2) R
        ⟨unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ), hW μ⟩))
    (f₁ f₂ : SphericalHeckeAlgebra.SphericalHecke G K R) : f₁ * f₂ = f₂ * f₁ :=
  (unitarySatakePolyAlgEquiv hnorm hdecomp hinter n q e_M T hW htri).injective
    (by rw [map_mul, map_mul, mul_comm])

end GeneralIwasawaSatake

section CanonicalAndRankOneModels

/-- Action homomorphism `HyperoctahedralWeyl r →* MulAut (Multiplicative (Fin r → ℤ))`. -/
def weylTorusMulAut (r : ℕ) :
    RelativeWeylInvariant.HyperoctahedralWeyl r →* MulAut (Multiplicative (Fin r → ℤ)) where
  toFun := RelativeWeylInvariant.weylMulEquiv
  map_one' := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd
    (one_smul (RelativeWeylInvariant.HyperoctahedralWeyl r) (Multiplicative.toAdd m))
  map_mul' w₁ w₂ := MulEquiv.ext fun m ↦
    congrArg Multiplicative.ofAdd (mul_smul w₁ w₂ (Multiplicative.toAdd m))

/-- Canonical Weyl-extended torus group `Multiplicative (Fin r → ℤ) ⋊ HyperoctahedralWeyl r`. -/
abbrev WeylTorusGroup (r : ℕ) : Type :=
  Multiplicative (Fin r → ℤ) ⋊[weylTorusMulAut r] RelativeWeylInvariant.HyperoctahedralWeyl r

/-- Split cocharacter torus subgroup `M = inl.range` inside `WeylTorusGroup r`. -/
abbrev weylTorusLevi (r : ℕ) : Subgroup (WeylTorusGroup r) :=
  (SemidirectProduct.inl : Multiplicative (Fin r → ℤ) →* WeylTorusGroup r).range

/-- Finite hyperoctahedral compact subgroup `K = inr.range` inside `WeylTorusGroup r`. -/
abbrev weylTorusCompact (r : ℕ) : Subgroup (WeylTorusGroup r) :=
  (SemidirectProduct.inr : RelativeWeylInvariant.HyperoctahedralWeyl r →* WeylTorusGroup r).range

/-- Commutativity of `weylTorusLevi r`. -/
theorem weylTorus_levi_comm (r : ℕ) (a b : weylTorusLevi r) : a * b = b * a := by
  rcases a with ⟨_, x, rfl⟩
  rcases b with ⟨_, y, rfl⟩
  apply Subtype.ext
  change SemidirectProduct.inl x * SemidirectProduct.inl y =
    SemidirectProduct.inl y * SemidirectProduct.inl x
  rw [← map_mul, ← map_mul, mul_comm]

/-- Normality of `leviCompact (weylTorusCompact r) (weylTorusLevi r)` in `weylTorusLevi r`. -/
theorem normal_weylTorusLeviCompact (r : ℕ) :
    (ConstantTermHom.leviCompact (weylTorusCompact r) (weylTorusLevi r)).Normal :=
  ConstantTermHom.normal_leviCompact_of_mul_comm _ _ (weylTorus_levi_comm r)

attribute [local instance] normal_weylTorusLeviCompact

/-- Trivial unipotent normalization in `WeylTorusGroup r`. -/
theorem weylTorus_hnorm (r : ℕ) :
    ∀ m ∈ weylTorusLevi r, ∀ u ∈ (⊥ : Subgroup (WeylTorusGroup r)),
      m * u * m⁻¹ ∈ (⊥ : Subgroup (WeylTorusGroup r)) := fun m _ u hu ↦ by
  rw [Subgroup.mem_bot] at hu ⊢
  rw [hu, mul_one, mul_inv_cancel]

/-- Iwasawa factorization `g = inl(g.left) * 1 * inr(g.right)` in `WeylTorusGroup r`. -/
theorem weylTorus_hdecomp (r : ℕ) :
    ∀ g : WeylTorusGroup r, ∃ m ∈ weylTorusLevi r,
      ∃ u ∈ (⊥ : Subgroup (WeylTorusGroup r)), ∃ k ∈ weylTorusCompact r, g = m * u * k :=
  fun g ↦ ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩, 1, Subgroup.one_mem ⊥,
    SemidirectProduct.inr g.right, ⟨g.right, rfl⟩, by
      rw [mul_one]
      apply SemidirectProduct.ext
      · simp
      · simp⟩

/-- Levi-compact intersection property in `WeylTorusGroup r`. -/
theorem weylTorus_hinter (r : ℕ) :
    ∀ ⦃m : WeylTorusGroup r⦄, m ∈ weylTorusLevi r →
      ∀ ⦃u : WeylTorusGroup r⦄, u ∈ (⊥ : Subgroup (WeylTorusGroup r)) →
        m * u ∈ weylTorusCompact r → m ∈ weylTorusCompact r := by
  rintro _ ⟨x, rfl⟩ u hu hmu
  rw [Subgroup.mem_bot] at hu
  rwa [hu, mul_one] at hmu

/-- Multiplicative equivalence identifying `weylTorusLevi r ⧸ leviCompact` with
`Multiplicative (Fin r → ℤ)`. -/
def weylTorusLeviQuotEquiv (r : ℕ) :
    (weylTorusLevi r ⧸ ConstantTermHom.leviCompact (weylTorusCompact r) (weylTorusLevi r)) ≃*
      Multiplicative (Fin r → ℤ) where
  toFun q := Quotient.liftOn' q (fun m ↦ m.1.left) fun m₁ m₂ h ↦ by
    have hk : (m₁⁻¹ * m₂ : weylTorusLevi r) ∈
        ConstantTermHom.leviCompact (weylTorusCompact r) (weylTorusLevi r) :=
      QuotientGroup.leftRel_apply.mp h
    rcases hk with ⟨w, hw⟩
    have hl0 := congrArg SemidirectProduct.left hw.symm
    rw [SemidirectProduct.left_inr] at hl0
    rcases m₁ with ⟨_, x₁, rfl⟩
    rcases m₂ with ⟨_, x₂, rfl⟩
    have hl : ((SemidirectProduct.inl x₁ : WeylTorusGroup r)⁻¹ *
        SemidirectProduct.inl x₂).left = 1 := hl0
    rwa [← map_inv, ← map_mul, SemidirectProduct.left_inl, inv_mul_eq_one] at hl
  invFun x := QuotientGroup.mk ⟨SemidirectProduct.inl x, ⟨x, rfl⟩⟩
  left_inv q := QuotientGroup.induction_on q fun ⟨_, _, rfl⟩ ↦ rfl
  right_inv _ := rfl
  map_mul' q₁ q₂ := QuotientGroup.induction_on q₁ fun ⟨_, x₁, rfl⟩ ↦
    QuotientGroup.induction_on q₂ fun ⟨_, x₂, rfl⟩ ↦ by
      change (SemidirectProduct.inl x₁ * SemidirectProduct.inl x₂ : WeylTorusGroup r).left =
        x₁ * x₂
      rw [← map_mul, SemidirectProduct.left_inl]

/-- Coset bijection `(WeylTorusGroup r ⧸ weylTorusCompact r) ≃ Multiplicative (Fin r → ℤ)`. -/
def weylTorusCosetEquiv (r : ℕ) :
    (WeylTorusGroup r ⧸ weylTorusCompact r) ≃ Multiplicative (Fin r → ℤ) where
  toFun q := Quotient.liftOn' q (fun g ↦ g.left) fun g₁ g₂ h ↦ by
    have hk : g₁⁻¹ * g₂ ∈ weylTorusCompact r := QuotientGroup.leftRel_apply.mp h
    rcases hk with ⟨w, hw⟩
    have hg₂ : g₂ = g₁ * SemidirectProduct.inr w := by rw [hw, mul_inv_cancel_left]
    rw [hg₂]
    simp
  invFun x := QuotientGroup.mk (SemidirectProduct.inl x)
  left_inv q := QuotientGroup.induction_on q fun g ↦
    QuotientGroup.eq.mpr ⟨g.right, SemidirectProduct.ext (by simp) (by simp)⟩
  right_inv _ := rfl

/-- Cartan double-coset $R$-module basis of `SphericalHecke (WeylTorusGroup r) K R`. -/
noncomputable def weylTorusCartanBasis (r : ℕ) (R : Type*) [CommRing R] :
    Module.Basis (DominantSatakeBasis.DomCochar r) R
      (SphericalHeckeAlgebra.SphericalHecke (WeylTorusGroup r) (weylTorusCompact r) R) := by
  let L : SphericalHeckeAlgebra.SphericalHecke (WeylTorusGroup r) (weylTorusCompact r) R ≃ₗ[R]
      RelativeWeylInvariant.weylInvariantSubalgebra r R :=
    { toFun := fun f ↦
        ⟨MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (weylTorusCosetEquiv r) f.toFinsupp), by
          intro w
          ext m
          let ν := Multiplicative.toAdd m
          have hm : m = Multiplicative.ofAdd ν := (ofAdd_toAdd m).symm
          rw [hm, RelativeWeylInvariant.coeff_weylAlgEquiv]
          change (Finsupp.equivMapDomain (weylTorusCosetEquiv r) f.toFinsupp)
              (Multiplicative.ofAdd (w⁻¹ • ν)) =
            (Finsupp.equivMapDomain (weylTorusCosetEquiv r) f.toFinsupp)
              (Multiplicative.ofAdd ν)
          rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
          have hsmul : (SemidirectProduct.inr w⁻¹ : WeylTorusGroup r) •
              (QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd ν)) :
                WeylTorusGroup r ⧸ weylTorusCompact r) =
              QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd (w⁻¹ • ν))) := by
            apply (weylTorusCosetEquiv r).injective
            change (SemidirectProduct.inr w⁻¹ *
              SemidirectProduct.inl (Multiplicative.ofAdd ν)).left =
              Multiplicative.ofAdd (w⁻¹ • ν)
            rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
              SemidirectProduct.right_inr, SemidirectProduct.left_inl, one_mul]
            rfl
          change f (QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd (w⁻¹ • ν)))) =
            f (QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd ν)))
          rw [← hsmul]
          exact f.apply_smul_of_mem ⟨w⁻¹, rfl⟩ _⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext <| by
        ext m
        rw [Subalgebra.coe_add]
        change (Finsupp.equivMapDomain (weylTorusCosetEquiv r) (f₁ + f₂).toFinsupp) m =
          (MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (weylTorusCosetEquiv r) f₁.toFinsupp) +
            MonoidAlgebra.ofCoeff
              (Finsupp.equivMapDomain (weylTorusCosetEquiv r) f₂.toFinsupp)).coeff m
        rw [SphericalHeckeAlgebra.SphericalHecke.toFinsupp_add]
        simp [Finsupp.equivMapDomain_apply]
      map_smul' := fun c f ↦ Subtype.ext <| by
        ext m
        rw [RingHom.id_apply, Subalgebra.coe_smul]
        change (Finsupp.equivMapDomain (weylTorusCosetEquiv r) (c • f).toFinsupp) m =
          (c • MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (weylTorusCosetEquiv r)
            f.toFinsupp)).coeff m
        rw [SphericalHeckeAlgebra.SphericalHecke.toFinsupp_smul]
        simp [Finsupp.equivMapDomain_apply]
      invFun := fun g ↦
        { toFinsupp := Finsupp.equivMapDomain (weylTorusCosetEquiv r).symm g.1.coeff
          left_invariant' := fun _ hk x ↦ by
            rcases hk with ⟨w, rfl⟩
            refine QuotientGroup.induction_on x fun y ↦ ?_
            rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
            have hact : weylTorusCosetEquiv r
                ((SemidirectProduct.inr w : WeylTorusGroup r) • QuotientGroup.mk y) =
                Multiplicative.ofAdd (w • Multiplicative.toAdd y.left) := by
              change (SemidirectProduct.inr w * y).left = _
              rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
                SemidirectProduct.right_inr, one_mul]
              rfl
            have hy : weylTorusCosetEquiv r (QuotientGroup.mk y) =
                Multiplicative.ofAdd (Multiplicative.toAdd y.left) := (ofAdd_toAdd y.left).symm
            rw [hact, hy]
            have hw := congrArg (fun h : RelativeWeylInvariant.TorusLaurent r R ↦
              h.coeff (Multiplicative.ofAdd (Multiplicative.toAdd y.left))) (g.2 w⁻¹)
            rw [RelativeWeylInvariant.coeff_weylAlgEquiv, inv_inv] at hw
            exact hw }
      left_inv := fun f ↦ SphericalHeckeAlgebra.SphericalHecke.toFinsupp_injective <| by
        ext x
        simp [Finsupp.equivMapDomain_apply]
      right_inv := fun g ↦ Subtype.ext <| by
        ext m
        simp [Finsupp.equivMapDomain_apply] }
  exact ((DominantSatakeBasis.weylOrbitBasis R r).map
    (weylInvariantBridgeEquiv r R).symm.toLinearEquiv).map L.symm

private lemma unitaryTorusSatakeHom_weylTorus_eq (n : ℕ) (R : Type*) [CommRing R]
    (f : SphericalHeckeAlgebra.SphericalHecke
      (WeylTorusGroup (n / 2)) (weylTorusCompact (n / 2)) R)
    (m : Multiplicative (Fin (n / 2) → ℤ)) :
    (unitaryTorusSatakeHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
      (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2)) f).coeff m =
      f (QuotientGroup.mk (SemidirectProduct.inl m)) := by
  let q_m : weylTorusLevi (n / 2) ⧸
      ConstantTermHom.leviCompact (weylTorusCompact (n / 2)) (weylTorusLevi (n / 2)) :=
    QuotientGroup.mk ⟨SemidirectProduct.inl m, ⟨m, rfl⟩⟩
  have hsymm : (weylTorusLeviQuotEquiv (n / 2)).symm m = q_m := rfl
  change (MonoidAlgebra.domCongr R R (weylTorusLeviQuotEquiv (n / 2))
    (ConstantTermHom.torusSatakeAlgHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
      (weylTorus_hinter (n / 2)) _ _ f)).coeff m = _
  rw [MonoidAlgebra.coeff_domCongr, hsymm]
  change ConstantTermHom.satakeConstantTerm (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
    (weylTorus_hinter (n / 2)) _ _ f q_m = _
  rw [ConstantTermHom.satakeConstantTerm_apply_mk]
  have hmod1 : (unramifiedHalfModulus n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
      ⟨SemidirectProduct.inl m, ⟨m, rfl⟩⟩ : R) = 1 := by
    change ((InertCartanModulus.inertHalfModulusHom n (1 : Rˣ) m : Rˣ) : R) = 1
    rw [(ofAdd_toAdd m).symm, InertCartanModulus.inertHalfModulusHom_ofAdd_eq_zpow,
      one_zpow, Units.val_one]
  rw [hmod1, one_mul]
  let u1 : (⊥ : Subgroup (WeylTorusGroup (n / 2))) ⧸
      ConstantTermHom.unipotentCompact (weylTorusCompact (n / 2)) ⊥ := QuotientGroup.mk 1
  have horb : ConstantTermHom.orbitalFinsupp (weylTorusCompact (n / 2))
      (weylTorusLevi (n / 2)) ⊥ f ⟨SemidirectProduct.inl m, ⟨m, rfl⟩⟩ =
      Finsupp.single u1 (f (QuotientGroup.mk (SemidirectProduct.inl m))) := by
    ext uK
    refine QuotientGroup.induction_on uK fun ⟨u, hu⟩ ↦ ?_
    have hu_eq : u = 1 := Subgroup.mem_bot.mp hu
    subst hu_eq
    change ConstantTermHom.orbitalFinsupp _ _ _ f _ u1 = Finsupp.single u1 _ u1
    rw [ConstantTermHom.orbitalFinsupp_apply, Finsupp.single_eq_same,
      ConstantTermHom.iwasawaFiber_mk, Subgroup.coe_one, mul_one]
  change (ConstantTermHom.orbitalFinsupp _ _ _ f _).sum (fun _ r ↦ r) = _
  rw [horb, Finsupp.sum_single_index rfl]

/-- Triangularity and $W_0$-invariance of `weylTorusCartanBasis` under `unitaryTorusSatakeHom`. -/
theorem weylTorus_satake_isTriangular (n : ℕ) (R : Type*) [CommRing R] :
    ∃ hW : ∀ μ, unitaryTorusSatakeHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
        (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
        (weylTorusCartanBasis (n / 2) R μ) ∈
        RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R,
      DominantSatakeBasis.IsSatakeTriangular n (1 : Rˣ)
        (fun μ ↦ weylInvariantBridgeEquiv (n / 2) R
          ⟨unitaryTorusSatakeHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
            (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
            (weylTorusCartanBasis (n / 2) R μ), hW μ⟩) := by
  have himg : ∀ μ : DominantSatakeBasis.DomCochar (n / 2),
      unitaryTorusSatakeHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
        (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
        (weylTorusCartanBasis (n / 2) R μ) = RelativeWeylInvariant.orbitSum μ.1 := fun μ ↦ by
    ext m
    rw [unitaryTorusSatakeHom_weylTorus_eq]
    change (Finsupp.equivMapDomain (weylTorusCosetEquiv (n / 2)).symm
      ((weylInvariantBridgeEquiv (n / 2) R).symm
        (DominantSatakeBasis.weylOrbitBasis R (n / 2) μ)).1.coeff)
      (QuotientGroup.mk (SemidirectProduct.inl m)) = _
    have horb : DominantSatakeBasis.weylOrbitBasis R (n / 2) μ =
        DominantSatakeBasis.orbitBasisElem R μ := Module.Basis.mk_apply _ _ μ
    rw [horb, coe_weylInvariantBridgeEquiv_symm_orbitBasisElem, Finsupp.equivMapDomain_apply,
      Equiv.symm_symm]
    rfl
  refine ⟨fun μ ↦ himg μ ▸ RelativeWeylInvariant.orbitSum_mem_weylInvariantSubalgebra μ.1, ?_⟩
  have hfam : (fun μ ↦ weylInvariantBridgeEquiv (n / 2) R
      ⟨unitaryTorusSatakeHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
        (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
        (weylTorusCartanBasis (n / 2) R μ),
        himg μ ▸ RelativeWeylInvariant.orbitSum_mem_weylInvariantSubalgebra μ.1⟩) =
      DominantSatakeBasis.canonicalSatakeFamily n (1 : Rˣ) := by
    funext μ
    apply Subtype.ext
    ext ν
    change (torusLaurentAddEquiv (n / 2) R
        (unitaryTorusSatakeHom (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
          (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
          (weylTorusCartanBasis (n / 2) R μ))).coeff ν = _
    rw [coeff_torusLaurentAddEquiv, himg μ]
    have h1 : ((InertCartanModulus.inertHalfModulusHom n (1 : Rˣ)
        (Multiplicative.ofAdd μ.1) : Rˣ) : R) = 1 := by
      rw [InertCartanModulus.inertHalfModulusHom_ofAdd_eq_zpow, one_zpow, Units.val_one]
    have hcanon : DominantSatakeBasis.canonicalSatakeFamily n (1 : Rˣ) μ =
        DominantSatakeBasis.orbitBasisElem R μ := by
      change ((InertCartanModulus.inertHalfModulusHom n (1 : Rˣ)
          (Multiplicative.ofAdd μ.1) : Rˣ) : R) • DominantSatakeBasis.orbitBasisElem R μ +
        (if μ.1 = 0 then 0 else ((1 : R) - 1) • 1) = _
      rw [h1, one_smul, sub_self, zero_smul, ite_self, add_zero]
    rw [hcanon, ← coe_weylInvariantBridgeEquiv_symm_orbitBasisElem (n / 2) R μ]
    change ((torusLaurentAddEquiv (n / 2) R).symm
      (DominantSatakeBasis.orbitBasisElem R μ).1).coeff (Multiplicative.ofAdd ν) = _
    rw [coeff_torusLaurentAddEquiv_symm, toAdd_ofAdd]
  rw [hfam]
  exact DominantSatakeBasis.isSatakeTriangular_canonicalSatakeFamily n (1 : Rˣ)

/-- Unconditional instantiation of `unitarySatakeWeylAlgEquiv` on the group-theoretic spherical
Hecke algebra `SphericalHecke (WeylTorusGroup (n / 2)) (weylTorusCompact (n / 2)) R`. -/
noncomputable def canonicalUnitarySatakeWeylEquiv (n : ℕ) (R : Type*) [CommRing R] :
    SphericalHeckeAlgebra.SphericalHecke
      (WeylTorusGroup (n / 2)) (weylTorusCompact (n / 2)) R ≃ₐ[R]
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R :=
  let hp := weylTorus_satake_isTriangular n R
  unitarySatakeWeylAlgEquiv (weylTorus_hnorm (n / 2)) (weylTorus_hdecomp (n / 2))
    (weylTorus_hinter (n / 2)) n (1 : Rˣ) (weylTorusLeviQuotEquiv (n / 2))
    (weylTorusCartanBasis (n / 2) R) hp.choose hp.choose_spec

/-- Unconditional polynomial Satake isomorphism on `WeylTorusGroup (n / 2)` for all $n$ and $R$. -/
noncomputable def canonicalUnitarySatakePolyEquiv (n : ℕ) (R : Type*) [CommRing R] :
    SphericalHeckeAlgebra.SphericalHecke
      (WeylTorusGroup (n / 2)) (weylTorusCompact (n / 2)) R ≃ₐ[R] MvPolynomial (Fin (n / 2)) R :=
  (canonicalUnitarySatakeWeylEquiv n R).trans
    (RelativeWeylInvariant.chevalleySatakeEquiv (n / 2) R).symm

/-- `joukowskyLaurentEquiv R` maps `q X + (q - 1)` onto `u2SphericalHeckePoly q`. -/
theorem joukowskyLaurentEquiv_u2Poly {R : Type*} [CommRing R] (q : R) :
    ((RelativeWeylInvariant.joukowskyLaurentEquiv R
      (Polynomial.C q * Polynomial.X + Polynomial.C (q - 1)) :
        RelativeWeylInvariant.laurentSelfReciprocalSubalgebra R) : LaurentPolynomial R) =
      DominantSatakeBasis.u2SphericalHeckePoly q := by
  have hC : ∀ c : R, ((RelativeWeylInvariant.joukowskyLaurentEquiv R (Polynomial.C c) :
      RelativeWeylInvariant.laurentSelfReciprocalSubalgebra R) : LaurentPolynomial R) =
      LaurentPolynomial.C c := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    exact (LaurentPolynomial.C_eq_algebraMap c).symm
  rw [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hC q, hC (q - 1),
    RelativeWeylInvariant.coe_joukowskyLaurentEquiv_X]
  rfl

/-- `joukowskyLaurentEquiv R` maps `q^2 X + (q - 1)` onto `u3SphericalHeckePoly q`. -/
theorem joukowskyLaurentEquiv_u3Poly {R : Type*} [CommRing R] (q : R) :
    ((RelativeWeylInvariant.joukowskyLaurentEquiv R
      (Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q - 1)) :
        RelativeWeylInvariant.laurentSelfReciprocalSubalgebra R) : LaurentPolynomial R) =
      DominantSatakeBasis.u3SphericalHeckePoly q := by
  have hC : ∀ c : R, ((RelativeWeylInvariant.joukowskyLaurentEquiv R (Polynomial.C c) :
      RelativeWeylInvariant.laurentSelfReciprocalSubalgebra R) : LaurentPolynomial R) =
      LaurentPolynomial.C c := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    exact (LaurentPolynomial.C_eq_algebraMap c).symm
  rw [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hC (q ^ 2), hC (q - 1),
    RelativeWeylInvariant.coe_joukowskyLaurentEquiv_X]
  rfl

/-- Rank-$1$ $U(2)$ Macdonald–Cartier element $q(X_0 + X_0^{-1}) + (q - 1)$. -/
noncomputable def u2WeylGenerator {R : Type*} [CommRing R] (q : R) :
    RelativeWeylInvariant.weylInvariantSubalgebra 1 R :=
  RelativeWeylInvariant.joukowskyTorusEquiv R (Polynomial.C q * Polynomial.X + Polynomial.C (q - 1))

/-- Rank-$1$ $U(3)$ Macdonald–Cartier element $q^2(X_0 + X_0^{-1}) + (q - 1)$. -/
noncomputable def u3WeylGenerator {R : Type*} [CommRing R] (q : R) :
    RelativeWeylInvariant.weylInvariantSubalgebra 1 R :=
  RelativeWeylInvariant.joukowskyTorusEquiv R
    (Polynomial.C (q ^ 2) * Polynomial.X + Polynomial.C (q - 1))

/-- Invertible affine substitution $Y \mapsto a Y + b$ on `Polynomial R` for `a ∈ Rˣ`. -/
noncomputable def affinePolyEquiv {R : Type*} [CommRing R] (a : Rˣ) (b : R) :
    Polynomial R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.C (a : R) * Polynomial.X + Polynomial.C b))
    (Polynomial.aeval (Polynomial.C (((a⁻¹ : Rˣ) : R)) * (Polynomial.X - Polynomial.C b)))
    (Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_mul, map_sub,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Polynomial.C_eq_algebraMap, ← Polynomial.C_eq_algebraMap]
      have hmul : Polynomial.C (((a⁻¹ : Rˣ) : R)) * Polynomial.C (a : R) = 1 := by
        rw [← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1]
      calc
        Polynomial.C (((a⁻¹ : Rˣ) : R)) *
            (Polynomial.C (a : R) * Polynomial.X + Polynomial.C b - Polynomial.C b)
            = (Polynomial.C (((a⁻¹ : Rˣ) : R)) * Polynomial.C (a : R)) * Polynomial.X := by ring
        _ = Polynomial.X := by rw [hmul, one_mul])
    (Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Polynomial.C_eq_algebraMap, ← Polynomial.C_eq_algebraMap]
      have hmul : Polynomial.C (a : R) * Polynomial.C (((a⁻¹ : Rˣ) : R)) = 1 := by
        rw [← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1]
      calc
        Polynomial.C (a : R) *
            (Polynomial.C (((a⁻¹ : Rˣ) : R)) * (Polynomial.X - Polynomial.C b)) + Polynomial.C b
            = (Polynomial.C (a : R) * Polynomial.C (((a⁻¹ : Rˣ) : R))) *
                (Polynomial.X - Polynomial.C b) + Polynomial.C b := by ring
        _ = Polynomial.X := by rw [hmul, one_mul, sub_add_cancel])

/-- $R$-algebra isomorphism `Polynomial R ≃ₐ[R] weylInvariantSubalgebra 1 R` sending `X` to
`u2WeylGenerator (q : R)` for `q ∈ Rˣ` (Cartier 1979 §3.3). -/
noncomputable def u2MacdonaldJoukowskyEquiv {R : Type*} [CommRing R] (q : Rˣ) :
    Polynomial R ≃ₐ[R] RelativeWeylInvariant.weylInvariantSubalgebra 1 R :=
  (affinePolyEquiv q ((q : R) - 1)).trans (RelativeWeylInvariant.joukowskyTorusEquiv R)

/-- $R$-algebra isomorphism `Polynomial R ≃ₐ[R] weylInvariantSubalgebra 1 R` sending `X` to
`u3WeylGenerator (q : R)` for `q ∈ Rˣ`. -/
noncomputable def u3MacdonaldJoukowskyEquiv {R : Type*} [CommRing R] (q : Rˣ) :
    Polynomial R ≃ₐ[R] RelativeWeylInvariant.weylInvariantSubalgebra 1 R :=
  (affinePolyEquiv (q ^ 2) ((q : R) - 1)).trans (RelativeWeylInvariant.joukowskyTorusEquiv R)

/-- Synthesis witness combining `u2MacdonaldJoukowskyEquiv`, `u3MacdonaldJoukowskyEquiv`,
`ConstantTermHom.affineBorelSatake_unipotentIndicator`, and the integral $q = 2$ non-unit
obstruction. -/
theorem rankOne_satake_and_affineBorel_witness :
    u2MacdonaldJoukowskyEquiv SatakeBaseChange.threeUnitQ Polynomial.X = u2WeylGenerator (3 : ℚ) ∧
      u3MacdonaldJoukowskyEquiv SatakeBaseChange.threeUnitQ Polynomial.X = u3WeylGenerator (3 : ℚ) ∧
      ConstantTermHom.affineBorelSatakeHom 3 ℤ
          (ConstantTermHom.affineBorelUnipotentIndicator 3) (QuotientGroup.mk 1) = 3 ∧
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) ∉
        Algebra.adjoin ℤ ({DominantSatakeBasis.u2SphericalHeckePoly (2 : ℤ)} :
          Set (LaurentPolynomial ℤ)) := by
  refine ⟨?_, ?_, ConstantTermHom.affineBorelSatake_unipotentIndicator,
    DominantSatakeBasis.not_mem_adjoin_u2SphericalHeckePoly_int_two.2⟩
  · rw [u2MacdonaldJoukowskyEquiv, AlgEquiv.trans_apply, affinePolyEquiv, AlgEquiv.ofAlgHom_apply,
      Polynomial.aeval_X]
    rfl
  · rw [u3MacdonaldJoukowskyEquiv, AlgEquiv.trans_apply, affinePolyEquiv, AlgEquiv.ofAlgHom_apply,
      Polynomial.aeval_X, Units.val_pow_eq_pow_val SatakeBaseChange.threeUnitQ 2]
    rfl

end CanonicalAndRankOneModels

end CartierSatakeIsomorphism

end UnramifiedUnitarySatake.SatakeMasterBridge

end
