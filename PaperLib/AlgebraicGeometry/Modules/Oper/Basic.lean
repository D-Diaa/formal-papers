/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.Polynomial.Derivation

/-!
# Algebraic $\mathrm{SL}_n$-Opers, Companion Matrices, and Drinfeld–Sokolov Gauge

Let $k$ be a commutative ring, let $R$ be a commutative $k$-algebra with a tangent derivation
$d \in \mathrm{Der}_k(R, R)$, and let $E$ be an $R$-module in a $(k, R, E)$-scalar tower.
All results in this module are proved under standard Lean axioms. This module formalizes:

1. **Principal nilpotent subdiagonal matrices and local oper perturbations**:
   `PaperLib.Matrix.principalNilpotentSubdiag`,
   `PaperLib.Matrix.trace_principalNilpotentSubdiag`,
   `PaperLib.Matrix.IsLocalOperMatrix`, and
   `PaperLib.Matrix.isLocalOperMatrix_add_iff_blockTriangular`.
2. **Filtered Leibniz connections, Kodaira–Spencer maps, and bundled $\mathrm{SL}_n$-opers**:
   `PaperLib.AlgebraicGeometry.IsGriffithsTransverse`,
   `PaperLib.AlgebraicGeometry.IsLeibnizConnection`,
   `PaperLib.AlgebraicGeometry.localGaugeConnection`,
   `PaperLib.AlgebraicGeometry.gradedKodairaSpencer`,
   `PaperLib.AlgebraicGeometry.standardFlagSubmodule`,
   `PaperLib.AlgebraicGeometry.SLOper`,
   `PaperLib.AlgebraicGeometry.SLOper.gradedQuotientEquiv`,
   `PaperLib.AlgebraicGeometry.SLOper.kodairaSpencerEquiv`,
   `PaperLib.AlgebraicGeometry.SLOper.ofLinearEquiv`, and
   `PaperLib.AlgebraicGeometry.standardSLOper`.
3. **Drinfeld–Sokolov superdiagonal linear isomorphism**:
   `PaperLib.AlgebraicGeometry.topRowFunctional`,
   `PaperLib.AlgebraicGeometry.unipotentGaugeFunctional`,
   `PaperLib.AlgebraicGeometry.superdiagAdDiff`,
   `PaperLib.AlgebraicGeometry.sum_superdiagAdDiff_eq_zero`, and
   `PaperLib.AlgebraicGeometry.drinfeldSokolovSuperdiagEquiv`.

## Main declarations

* `PaperLib.Matrix.principalNilpotentSubdiag`,
  `PaperLib.Matrix.trace_principalNilpotentSubdiag`,
  `PaperLib.Matrix.mulVec_principalNilpotentSubdiag`,
  `PaperLib.Matrix.IsLocalOperMatrix`,
  `PaperLib.Matrix.isLocalOperMatrix_add_iff_blockTriangular`.
* `PaperLib.AlgebraicGeometry.IsGriffithsTransverse`,
  `PaperLib.AlgebraicGeometry.IsLeibnizConnection`,
  `PaperLib.AlgebraicGeometry.localGaugeConnection`,
  `PaperLib.AlgebraicGeometry.isLeibnizConnection_localGaugeConnection`,
  `PaperLib.AlgebraicGeometry.connectionToSuccQuotient`,
  `PaperLib.AlgebraicGeometry.gradedKodairaSpencer`,
  `PaperLib.AlgebraicGeometry.standardFlagSubmodule`.
* `PaperLib.AlgebraicGeometry.SLOper`,
  `PaperLib.AlgebraicGeometry.SLOper.gradedQuotientEquiv`,
  `PaperLib.AlgebraicGeometry.SLOper.kodairaSpencerMap`,
  `PaperLib.AlgebraicGeometry.SLOper.kodairaSpencerEquiv`,
  `PaperLib.AlgebraicGeometry.SLOper.ofLinearEquiv`,
  `PaperLib.AlgebraicGeometry.standardSLOper`.
* `PaperLib.AlgebraicGeometry.topRowFunctional`,
  `PaperLib.AlgebraicGeometry.unipotentGaugeFunctional`,
  `PaperLib.AlgebraicGeometry.superdiagAdDiff`,
  `PaperLib.AlgebraicGeometry.sum_superdiagAdDiff_eq_zero`,
  `PaperLib.AlgebraicGeometry.drinfeldSokolov_superdiag_decomposition`,
  `PaperLib.AlgebraicGeometry.drinfeldSokolovSuperdiagEquiv`.

## References

* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves* (2004),
  Mathematical Surveys and Monographs 88, AMS, doi:10.1090/surv/088.
* V. G. Drinfel'd and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036, doi:10.1007/bf02105860.
-/

public section

/-! ### Principal nilpotent subdiagonal matrices and local oper perturbations -/

namespace PaperLib.Matrix

section Semiring

variable (R : Type*) [Semiring R]

/-- The principal nilpotent subdiagonal matrix $p_{-1} \in \mathrm{M}_n(R)$ with
$(p_{-1})_{i, j} = \delta_{i, j + 1}$. -/
@[expose]
def principalNilpotentSubdiag (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if i.1 = j.1 + 1 then 1 else 0

/-- Entrywise formula $(p_{-1})_{i, j} = \delta_{i, j + 1}$ for `principalNilpotentSubdiag`. -/
@[simp, grind =]
lemma principalNilpotentSubdiag_apply (n : ℕ) (i j : Fin n) :
    principalNilpotentSubdiag R n i j = if i.1 = j.1 + 1 then 1 else 0 := rfl

/-- The trace of $p_{-1}$ vanishes in any semiring $R$. -/
@[simp, grind =]
theorem trace_principalNilpotentSubdiag (n : ℕ) :
    (principalNilpotentSubdiag R n).trace = 0 := by
  simp [Matrix.trace, Matrix.diag]

variable {R} in
/-- Multiplying $v \in R^n$ by $p_{-1}$ shifts coordinates down by one step. -/
lemma mulVec_principalNilpotentSubdiag {n : ℕ} (v : Fin n → R) (i : Fin n) :
    (principalNilpotentSubdiag R n).mulVec v i =
      if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, principalNilpotentSubdiag_apply]
  split_ifs with hpos
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp [show (⟨i.1 - 1, by omega⟩ : Fin n).1 + 1 = i.1 by dsimp; omega]
    · exact fun j _ hj ↦ by
        simp [show i.1 ≠ j.1 + 1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ j.1 + 1 by omega]

variable {R} in
/-- A matrix $M \in \mathrm{M}_n(R)$ is in local oper companion form if $M_{j + 1, j} = 1$ and
$M_{i, j} = 0$ for all $i > j + 1$. -/
@[expose]
def IsLocalOperMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, i.1 = j.1 + 1 → M i j = 1) ∧ (∀ i j : Fin n, j.1 + 1 < i.1 → M i j = 0)

variable {R} in
/-- Entrywise characterization of `IsLocalOperMatrix`. -/
@[grind =]
lemma isLocalOperMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    IsLocalOperMatrix M ↔ (∀ i j : Fin n, i.1 = j.1 + 1 → M i j = 1) ∧
      (∀ i j : Fin n, j.1 + 1 < i.1 → M i j = 0) := Iff.rfl

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Adding $v \in \mathrm{M}_n(R)$ to $p_{-1}$ yields a local oper matrix iff $v$ is upper
triangular (`v.BlockTriangular id`). -/
@[simp, grind =]
theorem isLocalOperMatrix_add_iff_blockTriangular {n : ℕ} (v : Matrix (Fin n) (Fin n) R) :
    IsLocalOperMatrix (principalNilpotentSubdiag R n + v) ↔ v.BlockTriangular id := by
  refine ⟨fun ⟨hsub, hlow⟩ i j hij ↦ ?_,
    fun hv ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (show j.1 < i.1 from hij)) with hsub_eq | hlt
    · have h1 := hsub i j hsub_eq.symm
      simp only [Matrix.add_apply, principalNilpotentSubdiag_apply, hsub_eq.symm,
        ↓reduceIte] at h1
      exact left_eq_add.mp h1.symm
    · simpa [Nat.ne_of_gt hlt] using hlow i j hlt
  · simp [hij, @hv i j (Fin.lt_def.mpr (by dsimp; omega))]
  · simp [Nat.ne_of_gt hij, @hv i j (Fin.lt_def.mpr (by dsimp; omega))]

example [Nontrivial R] :
    ∃ M : Matrix (Fin 3) (Fin 3) R, IsLocalOperMatrix M ∧ M 1 0 ≠ 0 :=
  ⟨principalNilpotentSubdiag R 3 + 0,
    (isLocalOperMatrix_add_iff_blockTriangular 0).mpr (fun _ _ _ ↦ rfl), by simp⟩

example [Nontrivial R] :
    ∃ M : Matrix (Fin 3) (Fin 3) R, ¬ IsLocalOperMatrix M :=
  ⟨0, fun ⟨hsub, _⟩ ↦ zero_ne_one (hsub 1 0 rfl)⟩

end Ring

end PaperLib.Matrix

/-! ### Filtered Leibniz connections, Kodaira–Spencer maps, and $\mathrm{SL}_n$-opers -/

namespace PaperLib.AlgebraicGeometry

section FilteredConnections

/-- A $k$-linear operator `conn : E →ₗ[k] E` on an $R$-module $E$ is Griffiths transverse with
respect to $F : \mathrm{Fin}(n + 1) \to \mathrm{Sub}_R(E)$ if $\nabla(F_i) \subseteq F_{i + 1}$
for every $i \in \mathrm{Fin}\,n$. -/
@[expose]
def IsGriffithsTransverse {k R E : Type*} [CommRing k] [CommRing R] [AddCommGroup E]
    [Module k E] [Module R E] {n : ℕ} (F : Fin (n + 1) → Submodule R E)
    (conn : E →ₗ[k] E) : Prop :=
  ∀ i : Fin n, ∀ x ∈ F i.castSucc, conn x ∈ F i.succ

/-- Elementwise characterization of `IsGriffithsTransverse`. -/
@[grind =]
lemma isGriffithsTransverse_iff {k R E : Type*} [CommRing k] [CommRing R] [AddCommGroup E]
    [Module k E] [Module R E] {n : ℕ} (F : Fin (n + 1) → Submodule R E)
    (conn : E →ₗ[k] E) :
    IsGriffithsTransverse F conn ↔ ∀ i : Fin n, ∀ x ∈ F i.castSucc, conn x ∈ F i.succ :=
  Iff.rfl

/-- Standard ascending coordinate flag $F_m = \{v \in R^n \mid \forall j \ge m,\, v_j = 0\}$. -/
@[expose]
def standardFlagSubmodule (R : Type*) [Semiring R] (n m : ℕ) : Submodule R (Fin n → R) where
  carrier := {v : Fin n → R | ∀ j : Fin n, m ≤ j.1 → v j = 0}
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' _ _ := rfl
  smul_mem' _ {v} hv j hj := by simp [hv j hj]

/-- Membership characterization for the standard coordinate flag $F_m \subseteq R^n$. -/
@[grind =]
lemma mem_standardFlagSubmodule_iff {R : Type*} [Semiring R] {n m : ℕ} (v : Fin n → R) :
    v ∈ standardFlagSubmodule R n m ↔ ∀ j : Fin n, m ≤ j.1 → v j = 0 := Iff.rfl

variable {k R E : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup E] [Module k E] [Module R E]

/-- A $k$-linear endomorphism `conn : E →ₗ[k] E` is a Leibniz connection over
$d \in \mathrm{Der}_k(R, R)$ if $\nabla(r \cdot m) = d(r) \cdot m + r \cdot \nabla(m)$. -/
@[expose]
def IsLeibnizConnection (d : Derivation k R R) (conn : E →ₗ[k] E) : Prop :=
  ∀ (r : R) (m : E), conn (r • m) = d r • m + r • conn m

/-- Elementwise characterization of `IsLeibnizConnection`. -/
@[grind =]
lemma isLeibnizConnection_iff (d : Derivation k R R) (conn : E →ₗ[k] E) :
    IsLeibnizConnection d conn ↔
      ∀ (r : R) (m : E), conn (r • m) = d r • m + r • conn m := Iff.rfl

/-- Local gauge connection $\nabla_{d, M} \in \mathrm{End}_k(R^n)$ given coordinatewise by
$(\nabla_{d, M} v)_j = d(v_j) + (M v)_j$. -/
@[expose]
def localGaugeConnection {n : ℕ} (d : Derivation k R R) (M : Matrix (Fin n) (Fin n) R) :
    (Fin n → R) →ₗ[k] (Fin n → R) where
  toFun v := (fun j ↦ d (v j)) + M.mulVec v
  map_add' u v := by ext j; simp only [Pi.add_apply, map_add, Matrix.mulVec_add]; abel
  map_smul' c v := by
    ext j
    rw [show c • v = (algebraMap k R c) • v from
      funext fun i ↦ (algebraMap_smul R c (v i)).symm]
    simp only [Pi.add_apply, Pi.smul_apply, d.map_smul_of_tower, RingHom.id_apply,
      Matrix.mulVec_smul, algebraMap_smul, smul_add]

/-- Coordinatewise evaluation $(\nabla_{d, M} v)_j = d(v_j) + (M v)_j$. -/
@[simp, grind =]
lemma localGaugeConnection_apply {n : ℕ} (d : Derivation k R R) (M : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) (j : Fin n) : localGaugeConnection d M v j = d (v j) + M.mulVec v j := rfl

/-- For every $d \in \mathrm{Der}_k(R, R)$ and $M \in \mathrm{M}_n(R)$, $\nabla_{d, M}$ satisfies
the Leibniz connection rule over $d$. -/
theorem isLeibnizConnection_localGaugeConnection {n : ℕ} (d : Derivation k R R)
    (M : Matrix (Fin n) (Fin n) R) : IsLeibnizConnection d (localGaugeConnection d M) := by
  intro r v; ext j
  simp only [localGaugeConnection_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    Pi.add_apply, Matrix.mulVec_smul]
  ring

/-- Auxiliary $R$-linear map $U_{\mathrm{curr}} \to_R U_{\mathrm{succ}} /
(U_{\mathrm{curr}} \cap U_{\mathrm{succ}})$ induced by a Leibniz connection. -/
@[expose]
def connectionToSuccQuotient {d : Derivation k R R} {conn : E →ₗ[k] E}
    (hconn : IsLeibnizConnection d conn) (U_curr U_succ : Submodule R E)
    (hle : U_curr ≤ U_succ) (hcurr : ∀ m ∈ U_curr, conn m ∈ U_succ) :
    ↥U_curr →ₗ[R] (↥U_succ ⧸ U_curr.comap U_succ.subtype) where
  toFun m := Submodule.Quotient.mk ⟨conn m.1, hcurr m.1 m.2⟩
  map_add' m₁ m₂ := by
    rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add conn m₁.1 m₂.1)
  map_smul' r m := by
    simp only [RingHom.id_apply]
    have hsmul : (⟨conn (r • m).1, hcurr (r • m).1 (r • m).2⟩ : ↥U_succ) =
        ⟨d r • m.1, U_succ.smul_mem (d r) (hle m.2)⟩ + r • ⟨conn m.1, hcurr m.1 m.2⟩ :=
      Subtype.ext (hconn r m.1)
    have hzero : (Submodule.Quotient.mk ⟨d r • m.1, U_succ.smul_mem (d r) (hle m.2)⟩ :
        ↥U_succ ⧸ U_curr.comap U_succ.subtype) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (U_curr.smul_mem (d r) m.2)
    rw [hsmul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hzero, zero_add]

/-- Well-defined $R$-linear graded Kodaira–Spencer homomorphism
$\overline{\nabla} : U_{\mathrm{curr}} / (U_{\mathrm{prev}} \cap U_{\mathrm{curr}}) \to_R
U_{\mathrm{succ}} / (U_{\mathrm{curr}} \cap U_{\mathrm{succ}})$ sending $[m] \mapsto [\nabla(m)]$.
-/
@[expose]
def gradedKodairaSpencer {d : Derivation k R R} {conn : E →ₗ[k] E}
    (hconn : IsLeibnizConnection d conn) (U_prev U_curr U_succ : Submodule R E)
    (hle : U_curr ≤ U_succ) (hprev : ∀ m ∈ U_prev, conn m ∈ U_curr)
    (hcurr : ∀ m ∈ U_curr, conn m ∈ U_succ) :
    (↥U_curr ⧸ U_prev.comap U_curr.subtype) →ₗ[R]
      (↥U_succ ⧸ U_curr.comap U_succ.subtype) :=
  Submodule.liftQ (U_prev.comap U_curr.subtype)
    (connectionToSuccQuotient hconn U_curr U_succ hle hcurr) (fun m hm ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hm
      exact (Submodule.Quotient.mk_eq_zero (U_curr.comap U_succ.subtype)).mpr (hprev m.1 hm))

/-- Evaluation of `gradedKodairaSpencer` on a quotient class $[m] \mapsto [\nabla(m)]$. -/
@[simp, grind =]
lemma gradedKodairaSpencer_mk {d : Derivation k R R} {conn : E →ₗ[k] E}
    (hconn : IsLeibnizConnection d conn) (U_prev U_curr U_succ : Submodule R E)
    (hle : U_curr ≤ U_succ) (hprev : ∀ m ∈ U_prev, conn m ∈ U_curr)
    (hcurr : ∀ m ∈ U_curr, conn m ∈ U_succ) (m : ↥U_curr) :
    gradedKodairaSpencer hconn U_prev U_curr U_succ hle hprev hcurr (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨conn m.1, hcurr m.1 m.2⟩ := rfl

end FilteredConnections

/-! ### Bundled $\mathrm{SL}_n$-opers, Kodaira–Spencer equivalences, and transport -/

section SLOper

/-- A framed Beilinson–Drinfeld $\mathrm{SL}_n$-oper of rank $n \in \mathbb{N}$ on an
$R$-module $E$ over $d \in \mathrm{Der}_k(R, R)$: a $k$-linear Leibniz connection
$\nabla \in \mathrm{End}_k(E)$, an $R$-submodule filtration $F_\bullet : \mathrm{Fin}(n + 1) \to
\mathrm{Sub}_R(E)$, an $R$-linear trivializing frame $\Phi : R^n \xrightarrow{\sim} E$ adapted
to $F_\bullet$ ($F_i = \Phi(F_i^{\mathrm{std}})$), and a trace-zero local oper companion matrix
$M \in \mathrm{M}_n(R)$ intertwining $\nabla$ with $\nabla_{d, M}$. -/
@[ext]
structure SLOper (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]
    (d : Derivation k R R) (n : ℕ) (E : Type*) [AddCommGroup E] [Module k E] [Module R E]
    [IsScalarTower k R E] where
  /-- Underlying $k$-linear connection operator $\nabla \in \mathrm{End}_k(E)$. -/
  connection : E →ₗ[k] E
  /-- Ascending filtration $F_\bullet : \mathrm{Fin}(n + 1) \to \mathrm{Sub}_R(E)$ by
  $R$-submodules. -/
  filtration : Fin (n + 1) → Submodule R E
  /-- Trivializing $R$-linear frame equivalence $\Phi : R^n \simeq_R E$. -/
  frame : (Fin n → R) ≃ₗ[R] E
  /-- Local connection matrix $M \in \mathrm{M}_n(R)$ in the frame $\Phi$. -/
  gaugeMatrix : Matrix (Fin n) (Fin n) R
  /-- Leibniz connection law over $d$. -/
  isLeibniz : IsLeibnizConnection d connection
  /-- Local gauge compatibility $\nabla(\Phi(v)) = \Phi(\nabla_{d, M}(v))$ for all $v \in R^n$. -/
  connection_frame : ∀ v : Fin n → R,
    connection (frame v) = frame (localGaugeConnection d gaugeMatrix v)
  /-- Adapted-frame filtration $F_i = \Phi(F_i^{\mathrm{std}})$ for all
  $i \in \mathrm{Fin}(n + 1)$. -/
  filtration_frame : ∀ i : Fin (n + 1),
    filtration i = (standardFlagSubmodule R n i.1).map frame.toLinearMap
  /-- Local oper companion condition $M_{j + 1, j} = 1$ and $M_{i, j} = 0$ for $i > j + 1$. -/
  isLocalOperMatrix_gaugeMatrix : PaperLib.Matrix.IsLocalOperMatrix gaugeMatrix
  /-- Trace-zero $\mathfrak{sl}_n$ condition $\mathrm{tr}(M) = 0$. -/
  trace_gaugeMatrix : gaugeMatrix.trace = 0

namespace SLOper

variable {k R E : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
  {d : Derivation k R R} {n : ℕ}

private lemma mem_filtration_iff_symm (op : SLOper k R d n E) (i : Fin (n + 1)) (m : E) :
    m ∈ op.filtration i ↔ op.frame.symm m ∈ standardFlagSubmodule R n i.1 := by
  rw [op.filtration_frame i]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hv
    exact ⟨op.frame.symm m, hv, op.frame.apply_symm_apply m⟩

/-- Initial boundary condition $F_0 = \bot$ of an $\mathrm{SL}_n$-oper. -/
@[simp]
theorem filtration_zero (op : SLOper k R d n E) : op.filtration 0 = ⊥ := by
  rw [op.filtration_frame 0, Fin.val_zero, show standardFlagSubmodule R n 0 = ⊥ from by
    ext v; simp only [mem_standardFlagSubmodule_iff, zero_le, forall_true_left, Submodule.mem_bot]
    exact ⟨funext, fun h j ↦ congr_fun h j⟩, Submodule.map_bot]

/-- Exhaustion boundary condition $F_n = \top$ of an $\mathrm{SL}_n$-oper. -/
@[simp]
theorem filtration_rank (op : SLOper k R d n E) : op.filtration (Fin.last n) = ⊤ := by
  rw [op.filtration_frame (Fin.last n), Fin.val_last, show standardFlagSubmodule R n n = ⊤ from by
    ext v; simp only [mem_standardFlagSubmodule_iff, Submodule.mem_top, iff_true]
    intro j hj; omega, Submodule.map_top, LinearEquiv.range]

/-- Stepwise inclusion $F_i \le F_{i + 1}$ for all $i \in \mathrm{Fin}\,n$. -/
theorem filtration_le_succ (op : SLOper k R d n E) (i : Fin n) :
    op.filtration i.castSucc ≤ op.filtration i.succ := by
  rw [op.filtration_frame i.castSucc, op.filtration_frame i.succ]
  refine Submodule.map_mono fun v hv j hj ↦ ?_
  exact hv j (by dsimp at hj ⊢; omega)

/-- Membership in the zeroth filtration step $F_0 = \bot$ is equivalent to vanishing. -/
@[grind =]
lemma mem_filtration_zero_iff (op : SLOper k R d n E) (m : E) :
    m ∈ op.filtration 0 ↔ m = 0 := by
  rw [op.filtration_zero, Submodule.mem_bot]

/-- Every element of $E$ belongs to the top filtration step $F_n = \top$. -/
lemma mem_filtration_rank (op : SLOper k R d n E) (m : E) :
    m ∈ op.filtration (Fin.last n) := by
  rw [op.filtration_rank]; exact Submodule.mem_top

/-- Monotonicity $F_i \le F_j$ across indices $i \le j$ in $\mathrm{Fin}(n + 1)$. -/
theorem filtration_mono (op : SLOper k R d n E) {i j : Fin (n + 1)} (hij : i ≤ j) :
    op.filtration i ≤ op.filtration j := by
  rw [op.filtration_frame i, op.filtration_frame j]
  exact Submodule.map_mono fun v hv s hs ↦ hv s (le_trans hij hs)

/-- Griffiths transversality $\nabla(F_i) \subseteq F_{i + 1}$ for every $\mathrm{SL}_n$-oper. -/
theorem isGriffithsTransverse (op : SLOper k R d n E) :
    IsGriffithsTransverse op.filtration op.connection := by
  intro i m hm
  rw [op.mem_filtration_iff_symm] at hm ⊢
  let v := op.frame.symm m
  have hconv : op.frame.symm (op.connection m) = localGaugeConnection d op.gaugeMatrix v := by
    have hm' : m = op.frame v := (op.frame.apply_symm_apply m).symm
    conv_lhs => rw [hm', op.connection_frame v]
    exact op.frame.symm_apply_apply _
  rw [hconv]
  intro k hk
  have hvk : v k = 0 := hm k (by dsimp at hk ⊢; omega)
  rw [localGaugeConnection_apply, hvk, map_zero, zero_add, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero (M := R) fun s _ ↦ ?_
  by_cases hsi : i.1 ≤ s.1
  · have hvs : v s = 0 := hm s hsi
    rw [hvs, mul_zero]
  · have hlt : s.1 + 1 < k.1 := by dsimp at hk; omega
    rw [op.isLocalOperMatrix_gaugeMatrix.2 k s hlt, zero_mul]

/-- Stepwise Griffiths transversality $\nabla(F_i) \subseteq F_{i + 1}$
($i \in \mathrm{Fin}\,n$). -/
lemma connection_mem_succ (op : SLOper k R d n E) (i : Fin n) :
    ∀ m ∈ op.filtration i.castSucc, op.connection m ∈ op.filtration i.succ :=
  op.isGriffithsTransverse i

/-- Shifted Griffiths transversality $\nabla(F_{i - 1}) \subseteq F_i$ for $1 \le i < n$. -/
lemma connection_mem_of_mem_pred (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i) (hin : i < n) :
    ∀ m ∈ op.filtration ⟨i - 1, by omega⟩, op.connection m ∈ op.filtration ⟨i, by omega⟩ :=
  fun m hm ↦ by
    have hstep := op.connection_mem_succ ⟨i - 1, by omega⟩ m hm
    have hidx : (⟨i - 1, by omega⟩ : Fin n).succ = ⟨i, by omega⟩ := by
      ext; dsimp; omega
    rwa [hidx] at hstep

/-- Strict injectivity $\nabla(m) \in F_i \iff m \in F_{i - 1}$ for $m \in F_i$, $1 \le i < n$. -/
theorem connection_mem_iff_mem_pred (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i) (hin : i < n) :
    ∀ m ∈ op.filtration ⟨i, by omega⟩,
      op.connection m ∈ op.filtration ⟨i, by omega⟩ ↔ m ∈ op.filtration ⟨i - 1, by omega⟩ := by
  intro m hm
  refine ⟨fun hconn ↦ ?_, op.connection_mem_of_mem_pred hi0 hin m⟩
  rw [op.mem_filtration_iff_symm] at hm hconn ⊢
  let v := op.frame.symm m
  have hconv : op.frame.symm (op.connection m) = localGaugeConnection d op.gaugeMatrix v := by
    have hm' : m = op.frame v := (op.frame.apply_symm_apply m).symm
    conv_lhs => rw [hm', op.connection_frame v]
    exact op.frame.symm_apply_apply _
  rw [hconv] at hconn
  intro j hj
  by_cases hji : i ≤ j.1
  · exact hm j hji
  · have hj_eq : j = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp at hj ⊢; omega)
    have hstep := hconn ⟨i, hin⟩ (by dsimp; omega)
    have hvi : v ⟨i, hin⟩ = 0 := hm ⟨i, hin⟩ (by dsimp; omega)
    rw [localGaugeConnection_apply, hvi, map_zero, zero_add, Matrix.mulVec] at hstep
    have hsum : (op.gaugeMatrix ⟨i, hin⟩) ⬝ᵥ v = v ⟨i - 1, by omega⟩ := by
      rw [dotProduct, Finset.sum_eq_single ⟨i - 1, by omega⟩]
      · have h1 : op.gaugeMatrix ⟨i, hin⟩ ⟨i - 1, by omega⟩ = 1 :=
          op.isLocalOperMatrix_gaugeMatrix.1 ⟨i, hin⟩ ⟨i - 1, by omega⟩ (by dsimp; omega)
        rw [h1, one_mul]
      · intro s _ hs
        by_cases hsi : i ≤ s.1
        · have hvs : v s = 0 := hm s hsi
          rw [hvs, mul_zero]
        · have hs_lt : s.1 + 1 < i := by
            have hne : s.1 ≠ i - 1 := fun h ↦ hs (Fin.ext h)
            omega
          rw [op.isLocalOperMatrix_gaugeMatrix.2 ⟨i, hin⟩ s hs_lt, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum] at hstep
    change v j = 0
    rw [hj_eq]
    exact hstep

/-- Strict surjectivity: for $1 \le i < n$ and $y \in F_{i + 1}$, there exists $x \in F_i$ with
$y - \nabla(x) \in F_i$. -/
theorem exists_sub_connection_mem (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i) (hin : i < n) :
    ∀ y ∈ op.filtration ⟨i + 1, by omega⟩,
      ∃ x ∈ op.filtration ⟨i, by omega⟩, y - op.connection x ∈ op.filtration ⟨i, by omega⟩ := by
  intro y hy
  rw [op.mem_filtration_iff_symm] at hy
  let w := op.frame.symm y
  let v : Fin n → R := fun s ↦ if s.1 = i - 1 then w ⟨i, hin⟩ else 0
  refine ⟨op.frame v, ?_, ?_⟩
  · rw [op.mem_filtration_iff_symm, op.frame.symm_apply_apply]
    intro s hs
    have hs_ne : s.1 ≠ i - 1 := by dsimp at hs; omega
    simp [v, hs_ne]
  · rw [op.mem_filtration_iff_symm, map_sub, op.connection_frame v, op.frame.symm_apply_apply]
    intro s hs
    simp only [Pi.sub_apply, localGaugeConnection_apply]
    have hs_ne : s.1 ≠ i - 1 := by dsimp at hs; omega
    have hvs : v s = 0 := ite_eq_right_iff.mpr fun h ↦ (hs_ne h).elim
    rw [hvs, map_zero, zero_add, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single ⟨i - 1, by omega⟩]
    · simp only [v, ↓reduceIte]
      by_cases hsi : s.1 = i
      · have hs_eq : s = ⟨i, hin⟩ := Fin.ext hsi
        have h1 : op.gaugeMatrix s ⟨i - 1, by omega⟩ = 1 :=
          op.isLocalOperMatrix_gaugeMatrix.1 s ⟨i - 1, by omega⟩ (by dsimp; omega)
        rw [h1, one_mul, hs_eq, sub_self]
      · have hws : op.frame.symm y s = 0 := hy s (by dsimp at hs ⊢; omega)
        have hlt : (⟨i - 1, by omega⟩ : Fin n).1 + 1 < s.1 := by dsimp at hs ⊢; omega
        rw [op.isLocalOperMatrix_gaugeMatrix.2 s ⟨i - 1, by omega⟩ hlt, zero_mul, hws, sub_zero]
    · intro t _ ht
      have hvt : v t = 0 := ite_eq_right_iff.mpr fun h ↦ (ht (Fin.ext h)).elim
      rw [hvt, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Every graded piece $F_{i + 1} / (F_i \cap F_{i + 1})$ ($i \in \mathrm{Fin}\,n$) of an
$\mathrm{SL}_n$-oper is free of rank $1$ over $R$, via $[m] \mapsto \Phi^{-1}(m)_i$. -/
@[expose]
def gradedQuotientEquiv (op : SLOper k R d n E) (i : Fin n) :
    (↥(op.filtration i.succ) ⧸ (op.filtration i.castSucc).comap (op.filtration i.succ).subtype)
      ≃ₗ[R] R where
  toLinearMap :=
    Submodule.liftQ ((op.filtration i.castSucc).comap (op.filtration i.succ).subtype)
      { toFun := fun m ↦ op.frame.symm m.1 i
        map_add' := fun m₁ m₂ ↦ by simp
        map_smul' := fun r m ↦ by simp }
      (fun m hm ↦ by
        rw [Submodule.mem_comap, Submodule.subtype_apply, op.mem_filtration_iff_symm] at hm
        exact hm i (by dsimp; exact le_rfl))
  invFun r :=
    Submodule.Quotient.mk ⟨op.frame (fun j ↦ if j = i then r else 0), by
      rw [op.mem_filtration_iff_symm, op.frame.symm_apply_apply]
      intro j hj
      have hne : j ≠ i := fun h ↦ by subst h; dsimp at hj; omega
      simp [hne]⟩
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with | _ m =>
    rw [LinearMap.toFun_eq_coe, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
      op.mem_filtration_iff_symm, map_sub, op.frame.symm_apply_apply]
    have hm := (op.mem_filtration_iff_symm i.succ m.1).mp m.2
    intro j hj
    simp only [Pi.sub_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hlt : i.1 + 1 ≤ j.1 := by
        have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        dsimp at hj ⊢; omega
      simp [hji, hm j hlt]
  right_inv r := by
    simp

/-- Evaluation of `gradedQuotientEquiv` on a quotient class $[m] \mapsto \Phi^{-1}(m)_i$. -/
@[simp, grind =]
lemma gradedQuotientEquiv_mk (op : SLOper k R d n E) (i : Fin n)
    (m : ↥(op.filtration i.succ)) :
    op.gradedQuotientEquiv i (Submodule.Quotient.mk m) = op.frame.symm m.1 i := rfl

/-- The graded Kodaira–Spencer $R$-linear map $\overline{\nabla}_i : F_i / (F_{i - 1} \cap F_i)
\to_R F_{i + 1} / (F_i \cap F_{i + 1})$ at step $1 \le i < n$ of an $\mathrm{SL}_n$-oper. -/
@[expose]
def kodairaSpencerMap (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i) (hin : i < n) :
    (↥(op.filtration ⟨i, by omega⟩) ⧸
      (op.filtration ⟨i - 1, by omega⟩).comap (op.filtration ⟨i, by omega⟩).subtype) →ₗ[R]
      (↥(op.filtration ⟨i + 1, by omega⟩) ⧸
        (op.filtration ⟨i, by omega⟩).comap (op.filtration ⟨i + 1, by omega⟩).subtype) :=
  gradedKodairaSpencer op.isLeibniz (op.filtration ⟨i - 1, by omega⟩)
    (op.filtration ⟨i, by omega⟩) (op.filtration ⟨i + 1, by omega⟩)
    (op.filtration_le_succ ⟨i, hin⟩) (op.connection_mem_of_mem_pred hi0 hin)
    (op.connection_mem_succ ⟨i, hin⟩)

/-- Evaluation of the oper Kodaira–Spencer map on a quotient class $[m] \mapsto [\nabla(m)]$. -/
@[simp, grind =]
lemma kodairaSpencerMap_mk (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i) (hin : i < n)
    (m : ↥(op.filtration ⟨i, by omega⟩)) :
    op.kodairaSpencerMap hi0 hin (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨op.connection m.1, op.connection_mem_succ ⟨i, hin⟩ m.1 m.2⟩ := rfl

/-- Injectivity of the graded Kodaira–Spencer map at step $1 \le i < n$. -/
theorem kodairaSpencerMap_injective (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i)
    (hin : i < n) :
    Function.Injective (op.kodairaSpencerMap hi0 hin) := by
  intro q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | _ m₁ =>
  induction q₂ using Submodule.Quotient.induction_on with | _ m₂ =>
  rw [kodairaSpencerMap_mk, kodairaSpencerMap_mk, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, ← map_sub] at hq
  have hprev := (op.connection_mem_iff_mem_pred hi0 hin _ (sub_mem m₁.2 m₂.2)).mp hq
  rwa [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]

/-- Surjectivity of the graded Kodaira–Spencer map at step $1 \le i < n$. -/
theorem kodairaSpencerMap_surjective (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i)
    (hin : i < n) :
    Function.Surjective (op.kodairaSpencerMap hi0 hin) := by
  intro q
  induction q using Submodule.Quotient.induction_on with | _ y =>
  obtain ⟨x, hx, hyx⟩ := op.exists_sub_connection_mem hi0 hin y.1 y.2
  refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
  rw [kodairaSpencerMap_mk, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_sub, show op.connection x - y.1 =
      -(y.1 - op.connection x) by abel]
  exact neg_mem hyx

/-- Bijectivity of the graded Kodaira–Spencer map at step $1 \le i < n$. -/
theorem kodairaSpencerMap_bijective (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i)
    (hin : i < n) :
    Function.Bijective (op.kodairaSpencerMap hi0 hin) :=
  ⟨op.kodairaSpencerMap_injective hi0 hin, op.kodairaSpencerMap_surjective hi0 hin⟩

/-- Unconditional graded Kodaira–Spencer $R$-linear isomorphism
$\overline{\nabla}_i : F_i / (F_{i - 1} \cap F_i) \xrightarrow{\sim}
F_{i + 1} / (F_i \cap F_{i + 1})$ at every step $1 \le i < n$ of an $\mathrm{SL}_n$-oper. -/
noncomputable def kodairaSpencerEquiv (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i)
    (hin : i < n) :
    (↥(op.filtration ⟨i, by omega⟩) ⧸
      (op.filtration ⟨i - 1, by omega⟩).comap (op.filtration ⟨i, by omega⟩).subtype) ≃ₗ[R]
      (↥(op.filtration ⟨i + 1, by omega⟩) ⧸
        (op.filtration ⟨i, by omega⟩).comap (op.filtration ⟨i + 1, by omega⟩).subtype) :=
  LinearEquiv.ofBijective (op.kodairaSpencerMap hi0 hin) (op.kodairaSpencerMap_bijective hi0 hin)

/-- Evaluation of `kodairaSpencerEquiv` on a quotient class $[m] \mapsto [\nabla(m)]$. -/
@[simp, grind =]
lemma kodairaSpencerEquiv_mk (op : SLOper k R d n E) {i : ℕ} (hi0 : 1 ≤ i) (hin : i < n)
    (m : ↥(op.filtration ⟨i, by omega⟩)) :
    op.kodairaSpencerEquiv hi0 hin (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨op.connection m.1, op.connection_mem_succ ⟨i, hin⟩ m.1 m.2⟩ := by
  simp [kodairaSpencerEquiv]

/-- Transport an $\mathrm{SL}_n$-oper across an $R$-linear equivalence $e : E \xrightarrow{\sim}
E'$ between scalar-tower $R$-modules over $k$. -/
@[expose]
def ofLinearEquiv {E' : Type*} [AddCommGroup E'] [Module k E'] [Module R E']
    [IsScalarTower k R E'] (op : SLOper k R d n E) (e : E ≃ₗ[R] E') :
    SLOper k R d n E' where
  connection :=
    (e.toLinearMap.restrictScalars k).comp
      (op.connection.comp (e.symm.toLinearMap.restrictScalars k))
  filtration i := (op.filtration i).map e.toLinearMap
  frame := op.frame.trans e
  gaugeMatrix := op.gaugeMatrix
  isLeibniz r m := by
    change e (op.connection (e.symm (r • m))) = d r • m + r • e (op.connection (e.symm m))
    rw [e.symm.map_smul, op.isLeibniz r (e.symm m), map_add, e.map_smul, e.map_smul,
      e.apply_symm_apply]
  connection_frame v := by
    change e (op.connection (e.symm (e (op.frame v)))) =
      e (op.frame (localGaugeConnection d op.gaugeMatrix v))
    rw [e.symm_apply_apply, op.connection_frame]
  filtration_frame i := by
    ext x
    simp [op.filtration_frame i]
  isLocalOperMatrix_gaugeMatrix := op.isLocalOperMatrix_gaugeMatrix
  trace_gaugeMatrix := op.trace_gaugeMatrix

section OfLinearEquivSimp

variable {E' : Type*} [AddCommGroup E'] [Module k E'] [Module R E']
  [IsScalarTower k R E'] (op : SLOper k R d n E) (e : E ≃ₗ[R] E')

/-- Action of the transported oper connection $(e \circ \nabla \circ e^{-1})(m)$. -/
@[simp, grind =]
lemma ofLinearEquiv_connection_apply (m : E') :
    (op.ofLinearEquiv e).connection m = e (op.connection (e.symm m)) := rfl

/-- Transported filtration step $e(F_i)$ of `op.ofLinearEquiv e`. -/
@[simp, grind =]
lemma ofLinearEquiv_filtration (i : Fin (n + 1)) :
    (op.ofLinearEquiv e).filtration i = (op.filtration i).map e.toLinearMap := rfl

/-- Transported trivializing frame $e \circ \Phi$ of `op.ofLinearEquiv e`. -/
@[simp, grind =]
lemma ofLinearEquiv_frame : (op.ofLinearEquiv e).frame = op.frame.trans e := rfl

/-- Invariance of the local gauge matrix under `ofLinearEquiv`. -/
@[simp, grind =]
lemma ofLinearEquiv_gaugeMatrix : (op.ofLinearEquiv e).gaugeMatrix = op.gaugeMatrix := rfl

end OfLinearEquivSimp

end SLOper

end SLOper

/-! ### Standard rank-$n$ oper and non-vacuity checks -/

section StandardOper

/-- Standard rank-$n$ Beilinson–Drinfeld $\mathrm{SL}_n$-oper on $R^n$ over any $k$-derivation
$d \in \mathrm{Der}_k(R, R)$, equipped with $\nabla_{d, p_{-1}}$, the standard coordinate
filtration, $\mathrm{id}_{R^n}$, and $p_{-1}$. -/
@[expose]
def standardSLOper {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (d : Derivation k R R) (n : ℕ) : SLOper k R d n (Fin n → R) where
  connection := localGaugeConnection d (PaperLib.Matrix.principalNilpotentSubdiag R n)
  filtration i := standardFlagSubmodule R n i.1
  frame := LinearEquiv.refl R (Fin n → R)
  gaugeMatrix := PaperLib.Matrix.principalNilpotentSubdiag R n
  isLeibniz := isLeibnizConnection_localGaugeConnection d
    (PaperLib.Matrix.principalNilpotentSubdiag R n)
  connection_frame _ := rfl
  filtration_frame i := by simp [Submodule.map_id]
  isLocalOperMatrix_gaugeMatrix :=
    (PaperLib.Matrix.isLocalOperMatrix_add_iff_blockTriangular
      (0 : Matrix (Fin n) (Fin n) R)).mpr (fun _ _ _ ↦ rfl) |> fun h ↦ by simpa using h
  trace_gaugeMatrix := PaperLib.Matrix.trace_principalNilpotentSubdiag R n

section StandardSimp

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (d : Derivation k R R) (n : ℕ)

/-- Underlying connection of the standard rank-$n$ $\mathrm{SL}_n$-oper. -/
@[simp, grind =]
lemma standardSLOper_connection :
    (standardSLOper d n).connection =
      localGaugeConnection d (PaperLib.Matrix.principalNilpotentSubdiag R n) := rfl

/-- Underlying filtration of the standard rank-$n$ $\mathrm{SL}_n$-oper. -/
@[simp, grind =]
lemma standardSLOper_filtration (i : Fin (n + 1)) :
    (standardSLOper d n).filtration i = standardFlagSubmodule R n i.1 := rfl

/-- Underlying trivializing frame of the standard rank-$n$ $\mathrm{SL}_n$-oper. -/
@[simp, grind =]
lemma standardSLOper_frame : (standardSLOper d n).frame = LinearEquiv.refl R (Fin n → R) := rfl

/-- Underlying gauge matrix of the standard rank-$n$ $\mathrm{SL}_n$-oper. -/
@[simp, grind =]
lemma standardSLOper_gaugeMatrix :
    (standardSLOper d n).gaugeMatrix = PaperLib.Matrix.principalNilpotentSubdiag R n := rfl

end StandardSimp

example (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ (d : Derivation k (Polynomial k) (Polynomial k))
      (op : SLOper k (Polynomial k) d 3 (Fin 3 → Polynomial k)),
      d ≠ 0 ∧ op.connection (fun i ↦ if i = 0 then 1 else 0) ≠ 0 := by
  refine ⟨Polynomial.derivative' (R := k), standardSLOper Polynomial.derivative' 3,
    fun hd ↦ ?_, fun h ↦ ?_⟩
  · have hX : (Polynomial.derivative' (R := k)) Polynomial.X = 0 := by
      rw [hd, zero_apply]
    rw [Polynomial.derivative'_apply, Polynomial.derivative_X] at hX
    exact one_ne_zero hX
  · have h1 := congr_fun h 1
    simp [PaperLib.Matrix.mulVec_principalNilpotentSubdiag] at h1

example (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ (d : Derivation k (Polynomial k) (Polynomial k))
      (conn : Polynomial k →ₗ[k] Polynomial k), ¬ IsLeibnizConnection d conn := by
  refine ⟨Polynomial.derivative', LinearMap.id, fun h ↦ ?_⟩
  have hX := h Polynomial.X 1
  simp only [LinearMap.id_apply, smul_eq_mul, mul_one, Polynomial.derivative'_apply,
    Polynomial.derivative_X] at hX
  have h0 := congr_arg (· - Polynomial.X) hX
  simp at h0

example (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] [Nontrivial R] :
    ∃ (F : Fin 4 → Submodule R (Fin 3 → R)) (conn : (Fin 3 → R) →ₗ[k] (Fin 3 → R)),
      ¬ IsGriffithsTransverse F conn := by
  let conn₀ : (Fin 3 → R) →ₗ[k] (Fin 3 → R) :=
    { toFun := fun v i ↦ if i = 2 then v 0 else 0
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  refine ⟨fun i ↦ standardFlagSubmodule R 3 i.1, conn₀, fun h ↦ ?_⟩
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  have he₀ : e₀ ∈ standardFlagSubmodule R 3 1 := fun j hj ↦ by
    have hj0 : j ≠ 0 := fun h0 ↦ by subst h0; simp at hj
    simp [e₀, hj0]
  have hmem := h 1 e₀ he₀ 2 (by decide)
  simp [conn₀, e₀] at hmem

example {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [Nontrivial R]
    (d : Derivation k R R) (E : Type*) [AddCommGroup E] [Module k E] [Module R E]
    [IsScalarTower k R E] (op : SLOper k R d 2 E) : op.gaugeMatrix ≠ 0 := by
  intro h0
  have h10 := op.isLocalOperMatrix_gaugeMatrix.1 1 0 rfl
  simp [h0] at h10

end StandardOper

/-! ### Drinfeld–Sokolov superdiagonal linear isomorphism -/

section DrinfeldSokolovGauge

variable (R : Type*) [CommRing R]

/-- Top-row canonical coordinate functional $w_m : R^{m + 1} \to_R R$, $w_m(b) = \sum_{i = 0}^m
b_i$. -/
@[expose]
def topRowFunctional (m : ℕ) : (Fin (m + 1) → R) →ₗ[R] R where
  toFun b := ∑ i : Fin (m + 1), b i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Coordinate formula for the top-row functional $w_m(b) = \sum_{i = 0}^m b_i$. -/
@[simp, grind =]
lemma topRowFunctional_apply (m : ℕ) (b : Fin (m + 1) → R) :
    topRowFunctional R m b = ∑ i : Fin (m + 1), b i := rfl

/-- Unipotent gauge coordinate functional $g_m : R^{m + 1} \to_R R^m$, $g_m(b)_j =
\sum_{i = j + 1}^m b_i$. -/
@[expose]
def unipotentGaugeFunctional (m : ℕ) : (Fin (m + 1) → R) →ₗ[R] (Fin m → R) where
  toFun b j := ∑ i ∈ Finset.Ioi j.castSucc, b i
  map_add' _ _ := by ext j; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext j; simp [Finset.mul_sum]

/-- Coordinate evaluation of the unipotent gauge functional $g_m(b)_j =
\sum_{i > j} b_i$. -/
@[simp, grind =]
lemma unipotentGaugeFunctional_apply (m : ℕ) (b : Fin (m + 1) → R) (j : Fin m) :
    unipotentGaugeFunctional R m b j = ∑ i ∈ Finset.Ioi j.castSucc, b i := rfl

private lemma unipotentGaugeFunctional_succ_zero (m : ℕ) (b : Fin (m + 2) → R) :
    unipotentGaugeFunctional R (m + 1) b 0 = ∑ i : Fin (m + 1), b i.succ := by
  rw [unipotentGaugeFunctional_apply]
  have h : Finset.Ioi (0 : Fin (m + 2)) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext k; simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and]
    exact ⟨fun hk ↦ ⟨k.pred (Fin.ne_of_gt hk), Fin.succ_pred k _⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ Fin.succ_pos i⟩
  change ∑ i ∈ Finset.Ioi (0 : Fin (m + 2)), b i = _; rw [h, Finset.sum_map]; rfl

private lemma unipotentGaugeFunctional_succ_succ (m : ℕ) (b : Fin (m + 2) → R) (s : Fin m) :
    unipotentGaugeFunctional R (m + 1) b s.succ =
      unipotentGaugeFunctional R m (fun i ↦ b i.succ) s := by
  simp only [unipotentGaugeFunctional_apply]
  have h : Finset.Ioi (s.succ.castSucc : Fin (m + 2)) =
      (Finset.Ioi s.castSucc).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext k; simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun hk ↦ ?_, fun ⟨i, hi, hki⟩ ↦ ?_⟩
    · have hk0 : k ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hk)
      refine ⟨k.pred hk0, ?_, Fin.succ_pred k hk0⟩
      rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; simpa [Fin.castSucc_succ] using hk
    · subst hki; simpa [Fin.castSucc_succ] using Fin.succ_lt_succ_iff.mpr hi
  rw [h, Finset.sum_map]; rfl

/-- Recursive discrete difference operator $\Delta_m : R^m \to_R R^{m + 1}$ encoding the
superdiagonal action of $\mathrm{ad}(p_{-1})$, defined by $\Delta_0 = 0$,
$\Delta_{m + 1}(x)_0 = -x_0$, and
$\Delta_{m + 1}(x)_{s + 1} = \delta_{s, 0} x_0 + \Delta_m(x_{\bullet + 1})_s$. -/
@[expose]
def superdiagAdDiff : (m : ℕ) → (Fin m → R) →ₗ[R] (Fin (m + 1) → R)
  | 0 => 0
  | m + 1 =>
    { toFun := fun x i ↦ Fin.cases (-x 0)
        (fun s ↦ (if s.1 = 0 then x 0 else 0) + superdiagAdDiff m (fun j ↦ x j.succ) s) i
      map_add' := fun u v ↦ by
        ext i; refine Fin.cases (by simp; abel) (fun idx ↦ ?_) i
        simp only [Fin.cases_succ, Pi.add_apply]
        have hrec : superdiagAdDiff m (fun j ↦ u j.succ + v j.succ) idx =
            superdiagAdDiff m (fun t ↦ u t.succ) idx +
              superdiagAdDiff m (fun t ↦ v t.succ) idx :=
          congr_fun (LinearMap.map_add (superdiagAdDiff m)
            (fun t ↦ u t.succ) (fun t ↦ v t.succ)) idx
        rw [hrec]; split_ifs <;> abel
      map_smul' := fun r u ↦ by
        ext i; refine Fin.cases (by simp) (fun idx ↦ ?_) i
        simp only [Fin.cases_succ, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        have hrec : superdiagAdDiff m (fun j ↦ r * u j.succ) idx =
            r * superdiagAdDiff m (fun t ↦ u t.succ) idx :=
          congr_fun (LinearMap.map_smul (superdiagAdDiff m) r (fun t ↦ u t.succ)) idx
        rw [hrec]; split_ifs <;> ring }

/-- Base-case evaluation $\Delta_0(x)_i = 0$ for the superdiagonal difference operator. -/
@[simp, grind =]
lemma superdiagAdDiff_zero (x : Fin 0 → R) (i : Fin 1) : superdiagAdDiff R 0 x i = 0 := rfl

/-- Leading coordinate $\Delta_{m + 1}(x)_0 = -x_0$ of the superdiagonal difference operator. -/
@[simp, grind =]
lemma superdiagAdDiff_succ_zero (m : ℕ) (x : Fin (m + 1) → R) :
    superdiagAdDiff R (m + 1) x 0 = -x 0 := rfl

/-- Recursive coordinate formula for $\Delta_{m + 1}(x)_{s + 1}$ in terms of $x_0$ and
$\Delta_m(x_{\bullet + 1})_s$. -/
@[simp, grind =]
lemma superdiagAdDiff_succ_succ (m : ℕ) (x : Fin (m + 1) → R) (s : Fin (m + 1)) :
    superdiagAdDiff R (m + 1) x s.succ =
      (if s.1 = 0 then x 0 else 0) + superdiagAdDiff R m (fun j ↦ x j.succ) s := rfl

/-- Along every superdiagonal of length $m + 1$, $\sum_{i = 0}^m \Delta_m(x)_i = 0$. -/
@[simp, grind =]
theorem sum_superdiagAdDiff_eq_zero (m : ℕ) (x : Fin m → R) :
    ∑ i : Fin (m + 1), superdiagAdDiff R m x i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [superdiagAdDiff_succ_zero, superdiagAdDiff_succ_succ, Finset.sum_add_distrib,
      ih (fun j ↦ x j.succ), add_zero, Fin.sum_univ_succ]
    simp

/-- Existence of the Drinfeld–Sokolov decomposition $b_i = \delta_{i, 0} w_m(b) +
\Delta_m(g_m(b))_i$. -/
theorem drinfeldSokolov_superdiag_decomposition (m : ℕ) (b : Fin (m + 1) → R)
    (i : Fin (m + 1)) :
    (if i.1 = 0 then topRowFunctional R m b else 0) +
      superdiagAdDiff R m (unipotentGaugeFunctional R m b) i = b i := by
  induction m with
  | zero =>
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi; simp
  | succ m ih =>
    refine Fin.cases ?_ (fun s ↦ ?_) i
    · simp only [Fin.val_zero, ↓reduceIte, topRowFunctional_apply, superdiagAdDiff_succ_zero,
        unipotentGaugeFunctional_succ_zero, Fin.sum_univ_succ]; abel
    · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, zero_add, superdiagAdDiff_succ_succ]
      rw [show unipotentGaugeFunctional R (m + 1) b 0 =
            topRowFunctional R m (fun j ↦ b j.succ) from
          unipotentGaugeFunctional_succ_zero R m b,
        show (fun j : Fin m ↦ unipotentGaugeFunctional R (m + 1) b j.succ) =
          unipotentGaugeFunctional R m (fun j ↦ b j.succ) from
          funext (unipotentGaugeFunctional_succ_succ R m b)]
      exact ih (fun j ↦ b j.succ) s

/-- Uniqueness of the top-row coordinate $w = w_m(b)$ in the superdiagonal decomposition. -/
theorem eq_topRowFunctional_of_superdiag_eq {m : ℕ} {b : Fin (m + 1) → R} {w : R}
    {x : Fin m → R}
    (h : ∀ i : Fin (m + 1), (if i.1 = 0 then w else 0) + superdiagAdDiff R m x i = b i) :
    w = topRowFunctional R m b := by
  have hsum : ∑ i : Fin (m + 1), b i =
      ∑ i : Fin (m + 1), ((if i.1 = 0 then w else 0) + superdiagAdDiff R m x i) :=
    Finset.sum_congr rfl fun i _ ↦ (h i).symm
  rw [Finset.sum_add_distrib, sum_superdiagAdDiff_eq_zero, add_zero] at hsum
  rw [topRowFunctional_apply, hsum, Fin.sum_univ_succ]; simp

/-- Uniqueness of the unipotent gauge coordinate $x = g_m(b)$ in the superdiagonal decomposition. -/
theorem eq_unipotentGaugeFunctional_of_superdiag_eq {m : ℕ} {b : Fin (m + 1) → R} {w : R}
    {x : Fin m → R}
    (h : ∀ i : Fin (m + 1), (if i.1 = 0 then w else 0) + superdiagAdDiff R m x i = b i) :
    x = unipotentGaugeFunctional R m b := by
  induction m generalizing w with
  | zero => exact funext fun j ↦ j.elim0
  | succ m ih =>
    have hw : w = topRowFunctional R (m + 1) b := eq_topRowFunctional_of_superdiag_eq R h
    have h0 := h 0; simp only [Fin.val_zero, ↓reduceIte, superdiagAdDiff_succ_zero] at h0
    have hx0 : x 0 = unipotentGaugeFunctional R (m + 1) b 0 := by
      have hcat : w = b 0 + ∑ i : Fin (m + 1), b i.succ := by
        rw [hw, topRowFunctional_apply, Fin.sum_univ_succ]
      rw [unipotentGaugeFunctional_succ_zero]
      calc x 0 = w - (w + -x 0) := by abel
        _ = (b 0 + ∑ i : Fin (m + 1), b i.succ) - b 0 := by rw [h0, hcat]
        _ = ∑ i : Fin (m + 1), b i.succ := by abel
    have hxtail := ih (b := fun j ↦ b j.succ) (w := x 0) (x := fun j ↦ x j.succ)
      (fun s ↦ by simpa using h s.succ)
    ext j; refine Fin.cases hx0 (fun s ↦ ?_) j
    rw [unipotentGaugeFunctional_succ_succ]; exact congr_fun hxtail s

/-- Canonical Drinfeld–Sokolov superdiagonal $R$-linear isomorphism
$\Psi_m : R \times R^m \xrightarrow{\sim} R^{m + 1}$ given by
$\Psi_m(w, x)_i = \delta_{i, 0} w + \Delta_m(x)_i$ with inverse $\Psi_m^{-1}(b) = (w_m(b), g_m(b))$.
-/
@[expose]
def drinfeldSokolovSuperdiagEquiv (m : ℕ) :
    (R × (Fin m → R)) ≃ₗ[R] (Fin (m + 1) → R) where
  toFun p i := (if i.1 = 0 then p.1 else 0) + superdiagAdDiff R m p.2 i
  invFun b := (topRowFunctional R m b, unipotentGaugeFunctional R m b)
  left_inv p := Prod.ext
    (eq_topRowFunctional_of_superdiag_eq R (w := p.1) (x := p.2) (fun _ ↦ rfl)).symm
    (eq_unipotentGaugeFunctional_of_superdiag_eq R (w := p.1) (x := p.2) (fun _ ↦ rfl)).symm
  right_inv b := funext (drinfeldSokolov_superdiag_decomposition R m b)
  map_add' p₁ p₂ := by
    ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; split_ifs <;> abel
  map_smul' r p := by
    ext i; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, map_smul,
      smul_eq_mul]; split_ifs <;> ring

/-- Coordinate formula for the forward Drinfeld–Sokolov superdiagonal isomorphism $\Psi_m$. -/
@[simp, grind =]
lemma drinfeldSokolovSuperdiagEquiv_apply (m : ℕ) (p : R × (Fin m → R)) (i : Fin (m + 1)) :
    drinfeldSokolovSuperdiagEquiv R m p i =
      (if i.1 = 0 then p.1 else 0) + superdiagAdDiff R m p.2 i := rfl

/-- Evaluation of the inverse Drinfeld–Sokolov superdiagonal isomorphism
$\Psi_m^{-1}(b) = (w_m(b), g_m(b))$. -/
@[simp, grind =]
lemma drinfeldSokolovSuperdiagEquiv_symm_apply (m : ℕ) (b : Fin (m + 1) → R) :
    (drinfeldSokolovSuperdiagEquiv R m).symm b =
      (topRowFunctional R m b, unipotentGaugeFunctional R m b) := rfl

end DrinfeldSokolovGauge

end PaperLib.AlgebraicGeometry
