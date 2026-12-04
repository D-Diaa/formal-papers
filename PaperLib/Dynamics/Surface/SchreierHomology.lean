module

public import PaperLib.Dynamics.Surface.Origami
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cellular Schreier Homology and First Betti Rank of Origamis

This module develops the cellular first homology $H_1(O; R)$ of a combinatorial origami
$O = (\sigma_a, \sigma_b)$ via its dual Schreier cellular chain complex, establishes the
multiplicative $1$-cocycle and boundary laws for Fox–Schreier word chains, constructs the explicit
$R$-linear isomorphism $H_1(E; R) \simeq_R (\mathrm{Fin}\,2 \to R)$ on the trivial one-square torus
origami, and proves the cycle, boundary, and first Betti rank formulas
$\dim_K Z_1(O; K) = |\mathrm{Sq}| + 1$, $\dim_K B_1(O; K) = |V(O)| - 1$, and
$\dim_K H_1(O; K) = 2 g(O)$ for connected finite origamis over arbitrary fields.

## Main declarations

- `Dynamics.Origami.freeMonodromyHom`, `Dynamics.Origami.cornerWord`: free-group monodromy
  homomorphism $\rho_O : F_2 \to^* \mathrm{Sym}(\mathrm{Sq})$ and universal corner commutator word
  $c_0 = x_0^{-1} x_1^{-1} x_0 x_1$.
- `Dynamics.Origami.Chain0`, `Dynamics.Origami.Chain1`, `Dynamics.Origami.Chain2`,
  `Dynamics.Origami.chain0Single`, `Dynamics.Origami.chain1Basis`, `Dynamics.Origami.chain2Basis`,
  `Dynamics.Origami.schreierChain`: dual Schreier chain modules and Fox–Schreier word chains.
- `Dynamics.Origami.boundary1`, `Dynamics.Origami.vertexBoundaryChain`,
  `Dynamics.Origami.boundary2`, `Dynamics.Origami.Cycle1`, `Dynamics.Origami.Boundary1`,
  `Dynamics.Origami.Homology1`, `Dynamics.Origami.homologyMk`, `Dynamics.Origami.homologyLift`:
  cellular boundary operators, $1$-cycles, $1$-boundaries, and cellular first homology $H_1(O; R)$.
- `Dynamics.Origami.homology1TrivialEquiv`, `Dynamics.Origami.finrank_cycle1`,
  `Dynamics.Origami.finrank_boundary1`, `Dynamics.Origami.finrank_homology1`: explicit torus
  isomorphism $H_1(E; R) \simeq_R (\mathrm{Fin}\,2 \to R)$ and cycle, boundary, and first Betti
  ranks $\dim_K H_1(O; K) = 2 g(O)$.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section FreeMonodromyAndChains

variable {Sq : Type*}

/-- Free-group monodromy homomorphism $\rho_O : \mathrm{FreeGroup}(\mathrm{Fin}\,2) \to^*
\mathrm{Sym}(\mathrm{Sq})$ sending generator $0$ to `O.σa` and generator $1$ to `O.σb`. -/
def freeMonodromyHom (O : Origami Sq) : FreeGroup (Fin 2) →* Equiv.Perm Sq :=
  FreeGroup.lift ![O.σa, O.σb]

/-- Definitional formula for `O.freeMonodromyHom`. -/
lemma freeMonodromyHom_def (O : Origami Sq) :
    O.freeMonodromyHom = FreeGroup.lift ![O.σa, O.σb] := rfl

/-- Evaluation of `O.freeMonodromyHom` on the first free generator $x_0$. -/
@[simp, grind =]
lemma freeMonodromyHom_of_zero (O : Origami Sq) :
    O.freeMonodromyHom (FreeGroup.of 0) = O.σa := by
  simp [freeMonodromyHom_def]

/-- Evaluation of `O.freeMonodromyHom` on the second free generator $x_1$. -/
@[simp, grind =]
lemma freeMonodromyHom_of_one (O : Origami Sq) :
    O.freeMonodromyHom (FreeGroup.of 1) = O.σb := by
  simp [freeMonodromyHom_def]

/-- Evaluation of `O.freeMonodromyHom` on a free generator `FreeGroup.of i`. -/
@[grind =]
lemma freeMonodromyHom_of (O : Origami Sq) (i : Fin 2) :
    O.freeMonodromyHom (FreeGroup.of i) = ![O.σa, O.σb] i := by
  simp [freeMonodromyHom_def]

/-- Universal corner commutator word $c_0 := x_0^{-1} x_1^{-1} x_0 x_1 \in
\mathrm{FreeGroup}(\mathrm{Fin}\,2)$. -/
def cornerWord : FreeGroup (Fin 2) :=
  (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1

/-- Definitional formula for `Origami.cornerWord`. -/
lemma cornerWord_def :
    cornerWord = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := rfl

/-- Evaluation of `O.freeMonodromyHom` on `Origami.cornerWord` equals `O.cornerPerm`. -/
@[simp, grind =]
lemma freeMonodromyHom_cornerWord (O : Origami Sq) :
    O.freeMonodromyHom cornerWord = O.cornerPerm := by
  rw [cornerWord_def, cornerPerm_def]
  simp

/-- Evaluation of `O.freeMonodromyHom` on the expanded commutator word equals `O.cornerPerm`. -/
@[simp, grind =]
lemma freeMonodromyHom_commutator (O : Origami Sq) :
    O.freeMonodromyHom
      ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) =
      O.cornerPerm :=
  O.freeMonodromyHom_cornerWord

/-- The image of `O.freeMonodromyHom` equals `O.monodromySubgroup`. -/
theorem range_freeMonodromyHom (O : Origami Sq) :
    O.freeMonodromyHom.range = O.monodromySubgroup := by
  rw [freeMonodromyHom_def, FreeGroup.range_lift_eq_closure, monodromySubgroup_def]
  congr 1
  ext g
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩

/-- Every origami covering $p : O_1 \to O_2$ intertwines `freeMonodromyHom`. -/
theorem IsCovering.map_freeMonodromyHom {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (w : FreeGroup (Fin 2)) (s₁ : Sq₁) :
    p (O₁.freeMonodromyHom w s₁) = O₂.freeMonodromyHom w (p s₁) := by
  induction w using FreeGroup.induction_on generalizing s₁ with
  | one => rfl
  | of i =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simpa using hp.map_σa s₁
    · simpa using hp.map_σb s₁
  | inv_of i _ =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simpa using hp.map_σa_inv s₁
    · simpa using hp.map_σb_inv s₁
  | mul w₁ w₂ ih₁ ih₂ =>
    simp only [map_mul, Equiv.Perm.mul_apply, ih₁, ih₂]

/-- Dual Schreier $0$-chain module $C_0(O; R) := \mathrm{Sq} \to_0 R$ of an origami $O$. -/
abbrev Chain0 (_ : Origami Sq) (R : Type*) [Semiring R] : Type _ :=
  Sq →₀ R

/-- Basis $0$-chain $[s] \in C_0(O; R)$ supported on a square $s \in \mathrm{Sq}$. -/
noncomputable def chain0Single (O : Origami Sq) (R : Type*) [Semiring R] (s : Sq) : O.Chain0 R :=
  Finsupp.single s 1

/-- Definitional formula for `O.chain0Single R s`. -/
lemma chain0Single_def (O : Origami Sq) (R : Type*) [Semiring R] (s : Sq) :
    O.chain0Single R s = Finsupp.single s 1 := rfl

/-- Pointwise evaluation of `O.chain0Single R s` at a square `t : Sq`. -/
@[simp, grind =]
lemma chain0Single_apply (O : Origami Sq) (R : Type*) [Semiring R] [DecidableEq Sq]
    (s t : Sq) :
    O.chain0Single R s t = if s = t then 1 else 0 := by
  rw [chain0Single_def, Finsupp.single_apply]

/-- Dual Schreier $1$-chain module $C_1(O; R) := (\mathrm{Sq} \times \mathrm{Fin}\,2) \to_0 R$,
where coordinate $0$ indexes horizontal edges $s \to \sigma_a(s)$ and coordinate $1$ indexes
vertical edges $s \to \sigma_b(s)$. -/
abbrev Chain1 (_ : Origami Sq) (R : Type*) [CommRing R] : Type _ :=
  (Sq × Fin 2) →₀ R

/-- Basis $1$-chain $e_{s, i} \in C_1(O; R)$ on square $s \in \mathrm{Sq}$ in direction
$i \in \mathrm{Fin}\,2$. -/
noncomputable def chain1Basis (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) (i : Fin 2) :
    O.Chain1 R :=
  Finsupp.single (s, i) 1

/-- Definitional formula for `O.chain1Basis R s i`. -/
lemma chain1Basis_def (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) (i : Fin 2) :
    O.chain1Basis R s i = Finsupp.single (s, i) 1 := rfl

/-- Pointwise evaluation of `O.chain1Basis R s i` at `(t, j)`. -/
@[simp, grind =]
lemma chain1Basis_apply (O : Origami Sq) (R : Type*) [CommRing R] [DecidableEq Sq]
    (s t : Sq) (i j : Fin 2) :
    O.chain1Basis R s i (t, j) = if s = t ∧ i = j then 1 else 0 := by
  simp [chain1Basis_def, Finsupp.single_apply]

/-- Dual Schreier $2$-chain module $C_2(O; R) := V(O) \to_0 R$ generated by vertices $v \in V(O)$.
-/
abbrev Chain2 (O : Origami Sq) (R : Type*) [CommRing R] : Type _ :=
  O.Vertices →₀ R

/-- Basis $2$-chain $[v] \in C_2(O; R)$ supported on a vertex $v \in V(O)$. -/
noncomputable def chain2Basis (O : Origami Sq) (R : Type*) [CommRing R] (v : O.Vertices) :
    O.Chain2 R :=
  Finsupp.single v 1

/-- Definitional formula for `O.chain2Basis R v`. -/
lemma chain2Basis_def (O : Origami Sq) (R : Type*) [CommRing R] (v : O.Vertices) :
    O.chain2Basis R v = Finsupp.single v 1 := rfl

/-- Pointwise evaluation of `O.chain2Basis R v` at a vertex `w : O.Vertices`. -/
@[simp, grind =]
lemma chain2Basis_apply (O : Origami Sq) (R : Type*) [CommRing R] [DecidableEq O.Vertices]
    (v w : O.Vertices) :
    O.chain2Basis R v w = if v = w then 1 else 0 := by
  rw [chain2Basis_def, Finsupp.single_apply]

/-- Affine permutation of $\mathrm{Sq} \times C_1(O; R)$ associated to generator $i \in
\mathrm{Fin}\,2$, sending $(t, z) \mapsto (\rho_O(x_i)(t), e_{t, i} + z)$. -/
noncomputable def schreierStepPerm (O : Origami Sq) (R : Type*) [CommRing R] (i : Fin 2) :
    Equiv.Perm (Sq × O.Chain1 R) where
  toFun p := (O.freeMonodromyHom (FreeGroup.of i) p.1, O.chain1Basis R p.1 i + p.2)
  invFun p := ((O.freeMonodromyHom (FreeGroup.of i))⁻¹ p.1,
    -O.chain1Basis R ((O.freeMonodromyHom (FreeGroup.of i))⁻¹ p.1) i + p.2)
  left_inv p := by ext1 <;> simp [freeMonodromyHom_of]
  right_inv p := by ext1 <;> simp [freeMonodromyHom_of]

/-- Definitional evaluation of `O.schreierStepPerm R i` on `p : Sq × O.Chain1 R`. -/
lemma schreierStepPerm_def (O : Origami Sq) (R : Type*) [CommRing R] (i : Fin 2)
    (p : Sq × O.Chain1 R) :
    O.schreierStepPerm R i p =
      (O.freeMonodromyHom (FreeGroup.of i) p.1, O.chain1Basis R p.1 i + p.2) := rfl

/-- Explicit evaluation of `O.schreierStepPerm R i` on `(s, z)`. -/
@[simp, grind =]
lemma schreierStepPerm_apply (O : Origami Sq) (R : Type*) [CommRing R] (i : Fin 2)
    (s : Sq) (z : O.Chain1 R) :
    O.schreierStepPerm R i (s, z) = (![O.σa, O.σb] i s, Finsupp.single (s, i) 1 + z) := by
  simp [schreierStepPerm_def, chain1Basis_def, freeMonodromyHom_of]

/-- Explicit evaluation of `(O.schreierStepPerm R i)⁻¹` on `(s, z)`. -/
@[simp, grind =]
lemma schreierStepPerm_inv_apply (O : Origami Sq) (R : Type*) [CommRing R] (i : Fin 2)
    (s : Sq) (z : O.Chain1 R) :
    (O.schreierStepPerm R i)⁻¹ (s, z) =
      ((![O.σa, O.σb] i)⁻¹ s, -Finsupp.single ((![O.σa, O.σb] i)⁻¹ s, i) 1 + z) := by
  change ((O.freeMonodromyHom (FreeGroup.of i))⁻¹ s,
    -O.chain1Basis R ((O.freeMonodromyHom (FreeGroup.of i))⁻¹ s) i + z) = _
  simp [chain1Basis_def, freeMonodromyHom_of]

/-- Lifted free-group homomorphism $\tilde{\rho}_O : \mathrm{FreeGroup}(\mathrm{Fin}\,2) \to^*
\mathrm{Sym}(\mathrm{Sq} \times C_1(O; R))$ encoding Fox–Schreier $1$-cocycle word chains. -/
noncomputable def schreierLiftHom (O : Origami Sq) (R : Type*) [CommRing R] :
    FreeGroup (Fin 2) →* Equiv.Perm (Sq × O.Chain1 R) :=
  FreeGroup.lift (O.schreierStepPerm R)

/-- Definitional formula for `O.schreierLiftHom R`. -/
lemma schreierLiftHom_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.schreierLiftHom R = FreeGroup.lift (O.schreierStepPerm R) := rfl

/-- Evaluation of `O.schreierLiftHom R` on a free generator `FreeGroup.of i`. -/
@[simp, grind =]
lemma schreierLiftHom_of (O : Origami Sq) (R : Type*) [CommRing R] (i : Fin 2) :
    O.schreierLiftHom R (FreeGroup.of i) = O.schreierStepPerm R i := by
  simp [schreierLiftHom_def]

/-- Fox–Schreier word $1$-chain $c_O(w, s) \in C_1(O; R)$ of a word
$w \in \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ starting at square $s \in \mathrm{Sq}$. -/
noncomputable def schreierChain (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s : Sq) : O.Chain1 R :=
  (O.schreierLiftHom R w (s, 0)).2

/-- Definitional formula for `O.schreierChain R w s`. -/
lemma schreierChain_def (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s : Sq) :
    O.schreierChain R w s = (O.schreierLiftHom R w (s, 0)).2 := rfl

private lemma schreierLiftHom_apply (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s : Sq) (z : O.Chain1 R) :
    O.schreierLiftHom R w (s, z) = (O.freeMonodromyHom w s, O.schreierChain R w s + z) := by
  induction w using FreeGroup.induction_on generalizing s z with
  | one => simp [schreierChain_def]
  | of i => simp [schreierChain_def, freeMonodromyHom_of]
  | inv_of i _ => simp [schreierChain_def, freeMonodromyHom_of]
  | mul w₁ w₂ ih₁ ih₂ =>
    have hc : O.schreierChain R (w₁ * w₂) s =
        O.schreierChain R w₁ (O.freeMonodromyHom w₂ s) + O.schreierChain R w₂ s := by
      rw [schreierChain_def, map_mul, Equiv.Perm.mul_apply, ih₂ s 0, add_zero, ih₁]
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih₂, ih₁, hc, add_assoc]

/-- The Schreier chain of the identity word $1 \in F_2$ is $0$. -/
@[simp, grind =]
theorem schreierChain_one (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.schreierChain R 1 s = 0 := by
  simp [schreierChain_def]

/-- The Schreier chain of generator $x_i$ ($i \in \mathrm{Fin}\,2$) at square $s$ is the single
edge $e_{s, i}$. -/
@[simp, grind =]
theorem schreierChain_of (O : Origami Sq) (R : Type*) [CommRing R] (i : Fin 2) (s : Sq) :
    O.schreierChain R (FreeGroup.of i) s = Finsupp.single (s, i) 1 := by
  simp [schreierChain_def]

/-- Generator $x_0$ word chain equals `O.chain1Basis R s 0`. -/
theorem schreierChain_of_zero (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.schreierChain R (FreeGroup.of 0) s = O.chain1Basis R s 0 :=
  O.schreierChain_of R 0 s

/-- Generator $x_1$ word chain equals `O.chain1Basis R s 1`. -/
theorem schreierChain_of_one (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.schreierChain R (FreeGroup.of 1) s = O.chain1Basis R s 1 :=
  O.schreierChain_of R 1 s

/-- Multiplicative $1$-cocycle law for `O.schreierChain`:
$c_O(w_1 w_2, s) = c_O(w_1, \rho_O(w_2)(s)) + c_O(w_2, s)$. -/
theorem schreierChain_mul (O : Origami Sq) (R : Type*) [CommRing R]
    (w₁ w₂ : FreeGroup (Fin 2)) (s : Sq) :
    O.schreierChain R (w₁ * w₂) s =
      O.schreierChain R w₁ (O.freeMonodromyHom w₂ s) + O.schreierChain R w₂ s := by
  have h := congrArg Prod.snd (schreierLiftHom_apply O R (w₁ * w₂) s 0)
  rw [map_mul, Equiv.Perm.mul_apply, schreierLiftHom_apply O R w₂,
    schreierLiftHom_apply O R w₁] at h
  simpa using h.symm

/-- Inversion law for `O.schreierChain`: $c_O(w^{-1}, s) = -c_O(w, \rho_O(w^{-1})(s))$. -/
theorem schreierChain_inv (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s : Sq) :
    O.schreierChain R w⁻¹ s = -O.schreierChain R w (O.freeMonodromyHom w⁻¹ s) := by
  apply eq_neg_of_add_eq_zero_right
  have h := O.schreierChain_mul R w w⁻¹ s
  rw [mul_inv_cancel, schreierChain_one] at h
  exact h.symm

/-- Scalar-change compatibility of `O.schreierChain` along any ring homomorphism $f : R \to^{+*} S$.
-/
theorem mapRange_schreierChain {R S : Type*} [CommRing R] [CommRing S] (O : Origami Sq)
    (f : R →+* S) (w : FreeGroup (Fin 2)) (s : Sq) :
    Finsupp.mapRange f (map_zero f) (O.schreierChain R w s) = O.schreierChain S w s := by
  induction w using FreeGroup.induction_on generalizing s with
  | one => simp
  | of i => simp
  | inv_of i _ =>
    rw [O.schreierChain_inv, O.schreierChain_inv,
      Finsupp.mapRange_neg (hf' := map_neg f), O.schreierChain_of, O.schreierChain_of,
      Finsupp.mapRange_single, map_one]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [O.schreierChain_mul, O.schreierChain_mul,
      Finsupp.mapRange_add (hf' := map_add f), ih₁, ih₂]

/-- Cocycle expansion of `O.schreierChain` on a natural-number power $w^n$ as a sum over
orbit iterates. -/
lemma schreierChain_pow (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (n : ℕ) (s : Sq) :
    O.schreierChain R (w ^ n) s =
      ∑ k ∈ Finset.range n, O.schreierChain R w ((O.freeMonodromyHom w ^ k) s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', O.schreierChain_mul, map_pow, Finset.sum_range_succ, ih, add_comm]

/-- If $\rho_O(c)^m(t) = t$, then $c_O(c^{mq}, t) = q \cdot c_O(c^m, t)$. -/
lemma schreierChain_pow_mul (O : Origami Sq) (R : Type*) [CommRing R]
    (c : FreeGroup (Fin 2)) (m q : ℕ) (t : Sq)
    (hfix : (O.freeMonodromyHom c ^ m) t = t) :
    O.schreierChain R (c ^ (m * q)) t = (q : R) • O.schreierChain R (c ^ m) t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, O.schreierChain_mul, map_pow, hfix, ih, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]

end FreeMonodromyAndChains

section BoundariesAndFirstHomology

variable {Sq : Type*}

/-- First cellular boundary operator $\partial_1 : C_1(O; R) \to_R C_0(O; R)$ sending $e_{s, 0}$
to $[\sigma_a(s)] - [s]$ and $e_{s, 1}$ to $[\sigma_b(s)] - [s]$. -/
noncomputable def boundary1 (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Chain1 R →ₗ[R] O.Chain0 R :=
  Finsupp.linearCombination R fun e ↦
    Finsupp.single (![O.σa, O.σb] e.2 e.1) 1 - Finsupp.single e.1 1

/-- Definitional unfolding of `Origami.boundary1`. -/
lemma boundary1_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.boundary1 R =
      Finsupp.linearCombination R fun e ↦
        Finsupp.single (![O.σa, O.σb] e.2 e.1) 1 - Finsupp.single e.1 1 := rfl

/-- Evaluation of `Origami.boundary1` on a single edge $1$-chain `Finsupp.single (s, i) r`. -/
@[simp, grind =]
lemma boundary1_single (O : Origami Sq) (R : Type*) [CommRing R]
    (s : Sq) (i : Fin 2) (r : R) :
    O.boundary1 R (Finsupp.single (s, i) r) =
      Finsupp.single (![O.σa, O.σb] i s) r - Finsupp.single s r := by
  simp [boundary1_def, smul_sub]

/-- First cellular boundary of the horizontal basis $1$-chain $e_{s, 0}$. -/
lemma boundary1_chain1Basis_zero (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.boundary1 R (O.chain1Basis R s 0) = O.chain0Single R (O.σa s) - O.chain0Single R s := by
  simp [chain1Basis_def, chain0Single_def]

/-- First cellular boundary of the vertical basis $1$-chain $e_{s, 1}$. -/
lemma boundary1_chain1Basis_one (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.boundary1 R (O.chain1Basis R s 1) = O.chain0Single R (O.σb s) - O.chain0Single R s := by
  simp [chain1Basis_def, chain0Single_def]

/-- For every word $w \in F_2$ and square $s$, $\partial_1(c_O(w, s)) = [\rho_O(w)(s)] - [s]$. -/
theorem boundary1_schreierChain (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (s : Sq) :
    O.boundary1 R (O.schreierChain R w s) =
      Finsupp.single (O.freeMonodromyHom w s) 1 - Finsupp.single s 1 := by
  induction w using FreeGroup.induction_on generalizing s with
  | one => simp
  | of i => fin_cases i <;> simp
  | inv_of i _ =>
    rw [O.schreierChain_inv, map_neg, O.schreierChain_of]
    fin_cases i <;> simp
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [O.schreierChain_mul, map_add, ih₁, ih₂, map_mul, Equiv.Perm.mul_apply]
    abel

private lemma apply_eq_iff_eq_symm (σ : Equiv.Perm Sq) (s t : Sq) :
    σ s = t ↔ s = σ.symm t :=
  ⟨fun h ↦ h ▸ (σ.symm_apply_apply s).symm, fun h ↦ h ▸ σ.apply_symm_apply t⟩

/-- Coordinate formula for `Origami.boundary1` at a square `t`. -/
lemma boundary1_apply (O : Origami Sq) (R : Type*) [CommRing R] (y : O.Chain1 R) (t : Sq) :
    O.boundary1 R y t =
      y (O.σa⁻¹ t, 0) - y (t, 0) + y (O.σb⁻¹ t, 1) - y (t, 1) := by
  classical
  have hlin : (Finsupp.lapply (R := R) t).comp (O.boundary1 R) =
      Finsupp.lapply (R := R) (O.σa⁻¹ t, 0) - Finsupp.lapply (R := R) (t, 0) +
        Finsupp.lapply (R := R) (O.σb⁻¹ t, 1) - Finsupp.lapply (R := R) (t, 1) := by
    refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [Finsupp.single_apply, apply_eq_iff_eq_symm]
  exact LinearMap.congr_fun hlin y

private lemma schreierChain_pow_step (O : Origami Sq) (R : Type*) [CommRing R]
    (w : FreeGroup (Fin 2)) (m : ℕ) (s : Sq)
    (hfix : (O.freeMonodromyHom w ^ m) s = s) :
    O.schreierChain R (w ^ m) (O.freeMonodromyHom w s) = O.schreierChain R (w ^ m) s := by
  have hcomm : w * w ^ m = w ^ m * w := (pow_succ' w m).symm.trans (pow_succ w m)
  have h1 := O.schreierChain_mul R w (w ^ m) s
  have h2 := O.schreierChain_mul R (w ^ m) w s
  rw [hcomm, map_pow, hfix, add_comm] at h1
  exact add_right_cancel (h2.symm.trans h1)

/-- The vertex boundary chain $c_O(c_0^{e_O([s]_O)}, s)$ depends only on the vertex class
`O.vertexMk s` for arbitrary (possibly infinite) square sets `Sq`. -/
theorem schreierChain_cornerWord_eq_of_vertexMk_eq (O : Origami Sq) (R : Type*) [CommRing R]
    {s₁ s₂ : Sq} (h : O.vertexMk s₁ = O.vertexMk s₂) :
    O.schreierChain R (cornerWord ^ O.vertexRamification (O.vertexMk s₁)) s₁ =
      O.schreierChain R (cornerWord ^ O.vertexRamification (O.vertexMk s₂)) s₂ := by
  rw [h]
  set m := O.vertexRamification (O.vertexMk s₂)
  have hstep : ∀ x : Sq, O.vertexRamification (O.vertexMk x) = m →
      O.schreierChain R (cornerWord ^ m) (O.cornerPerm x) =
        O.schreierChain R (cornerWord ^ m) x := fun x hx ↦ by
    have hfix : (O.freeMonodromyHom cornerWord ^ m) x = x := by
      rw [freeMonodromyHom_cornerWord, ← hx, vertexRamification_vertexMk]
      exact O.cornerPerm.pow_minimalPeriod x
    simpa [freeMonodromyHom_cornerWord] using schreierChain_pow_step O R cornerWord m x hfix
  rcases (O.vertexMk_eq_iff s₂ s₁).mp h.symm with ⟨k, rfl⟩
  clear h
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply,
      hstep _ (by rw [O.vertexMk_cornerPerm_zpow_apply]), ih]
  | pred n ih =>
    have h1 := (hstep ((O.cornerPerm ^ (-(n : ℤ) - 1)) s₂)
      (by rw [O.vertexMk_cornerPerm_zpow_apply])).symm
    have h2 : O.cornerPerm ((O.cornerPerm ^ (-(n : ℤ) - 1)) s₂) = (O.cornerPerm ^ (-(n : ℤ))) s₂ :=
      by rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
    rwa [h2, ih] at h1

/-- Canonical $1$-chain boundary of a vertex $v \in V(O)$, equal to $c_O(c_0^{e_O(v)}, s)$ for any
square $s$ representing $v$. -/
noncomputable def vertexBoundaryChain (O : Origami Sq) (R : Type*) [CommRing R]
    (v : O.Vertices) : O.Chain1 R :=
  Quotient.liftOn v
    (fun s ↦ O.schreierChain R (cornerWord ^ O.vertexRamification (O.vertexMk s)) s)
    fun s₁ s₂ hrel ↦
      O.schreierChain_cornerWord_eq_of_vertexMk_eq R ((O.vertexMk_eq_iff s₁ s₂).mpr hrel)

/-- Definitional unfolding of `Origami.vertexBoundaryChain`. -/
lemma vertexBoundaryChain_def (O : Origami Sq) (R : Type*) [CommRing R] (v : O.Vertices) :
    O.vertexBoundaryChain R v =
      Quotient.liftOn v
        (fun s ↦ O.schreierChain R (cornerWord ^ O.vertexRamification (O.vertexMk s)) s)
        (fun s₁ s₂ hrel ↦
          O.schreierChain_cornerWord_eq_of_vertexMk_eq R
            ((O.vertexMk_eq_iff s₁ s₂).mpr hrel)) := rfl

/-- Evaluation of `Origami.vertexBoundaryChain` on a quotient vertex class `O.vertexMk s`. -/
@[simp, grind =]
lemma vertexBoundaryChain_vertexMk (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.vertexBoundaryChain R (O.vertexMk s) =
      O.schreierChain R (cornerWord ^ O.vertexRamification (O.vertexMk s)) s := rfl

/-- Second cellular boundary operator $\partial_2 : C_2(O; R) \to_R C_1(O; R)$ sending each vertex
basis element $[v]$ to `O.vertexBoundaryChain R v`. -/
noncomputable def boundary2 (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Chain2 R →ₗ[R] O.Chain1 R :=
  Finsupp.linearCombination R (O.vertexBoundaryChain R)

/-- Definitional unfolding of `Origami.boundary2`. -/
lemma boundary2_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.boundary2 R = Finsupp.linearCombination R (O.vertexBoundaryChain R) := rfl

/-- Evaluation of `Origami.boundary2` on a single vertex $2$-chain `Finsupp.single v r`. -/
@[simp, grind =]
lemma boundary2_single (O : Origami Sq) (R : Type*) [CommRing R] (v : O.Vertices) (r : R) :
    O.boundary2 R (Finsupp.single v r) = r • O.vertexBoundaryChain R v := by
  simp [boundary2_def]

/-- Evaluation of `Origami.boundary2` on a basis $2$-chain `O.chain2Basis R v`. -/
@[simp, grind =]
lemma boundary2_chain2Basis (O : Origami Sq) (R : Type*) [CommRing R] (v : O.Vertices) :
    O.boundary2 R (O.chain2Basis R v) = O.vertexBoundaryChain R v := by
  rw [chain2Basis_def, boundary2_single, one_smul]

/-- Chain-complex boundary identity $\partial_1 \circ \partial_2 = 0$. -/
@[simp, grind =]
theorem boundary1_comp_boundary2 (O : Origami Sq) (R : Type*) [CommRing R] :
    (O.boundary1 R).comp (O.boundary2 R) = 0 := by
  refine Finsupp.lhom_ext' fun v ↦ LinearMap.ext fun r ↦ ?_
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary2_single, map_smul,
    vertexBoundaryChain_vertexMk, boundary1_schreierChain, map_pow, freeMonodromyHom_cornerWord,
    LinearMap.zero_apply]
  have hfix : (O.cornerPerm ^ O.vertexRamification (O.vertexMk s)) s = s := by
    rw [vertexRamification_vertexMk]
    exact O.cornerPerm.pow_minimalPeriod s
  rw [hfix, sub_self, smul_zero]

/-- Pointwise chain-complex identity $\partial_1(\partial_2(w)) = 0$. -/
@[simp, grind =]
lemma boundary1_boundary2_apply (O : Origami Sq) (R : Type*) [CommRing R] (w : O.Chain2 R) :
    O.boundary1 R (O.boundary2 R w) = 0 :=
  LinearMap.congr_fun (O.boundary1_comp_boundary2 R) w

/-- Submodule $Z_1(O; R) := \ker(\partial_1) \le C_1(O; R)$ of cellular $1$-cycles. -/
noncomputable def Cycle1 (O : Origami Sq) (R : Type*) [CommRing R] :
    Submodule R (O.Chain1 R) :=
  LinearMap.ker (O.boundary1 R)

/-- Definitional unfolding of `Origami.Cycle1`. -/
lemma Cycle1_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Cycle1 R = LinearMap.ker (O.boundary1 R) := rfl

/-- Membership characterization for `Origami.Cycle1`: $x \in Z_1(O; R) \iff \partial_1(x) = 0$. -/
@[simp, grind =]
lemma mem_cycle1_iff (O : Origami Sq) (R : Type*) [CommRing R] (x : O.Chain1 R) :
    x ∈ O.Cycle1 R ↔ O.boundary1 R x = 0 := Iff.rfl

/-- Submodule $B_1(O; R) := \mathrm{im}(\partial_2) \le C_1(O; R)$ of cellular $1$-boundaries. -/
noncomputable def Boundary1 (O : Origami Sq) (R : Type*) [CommRing R] :
    Submodule R (O.Chain1 R) :=
  LinearMap.range (O.boundary2 R)

/-- Definitional unfolding of `Origami.Boundary1`. -/
lemma Boundary1_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Boundary1 R = LinearMap.range (O.boundary2 R) := rfl

/-- Membership characterization for `Origami.Boundary1`. -/
@[simp, grind =]
lemma mem_boundary1_iff (O : Origami Sq) (R : Type*) [CommRing R] (x : O.Chain1 R) :
    x ∈ O.Boundary1 R ↔ ∃ w : O.Chain2 R, O.boundary2 R w = x := Iff.rfl

/-- Every cellular $1$-boundary is a $1$-cycle: $B_1(O; R) \le Z_1(O; R)$. -/
theorem Boundary1_le_Cycle1 (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Boundary1 R ≤ O.Cycle1 R := by
  rintro x ⟨w, rfl⟩
  exact O.boundary1_boundary2_apply R w

/-- Submodule of $Z_1(O; R)$ cut out by cellular $1$-boundaries $B_1(O; R)$. -/
noncomputable def Boundary1InCycle1 (O : Origami Sq) (R : Type*) [CommRing R] :
    Submodule R ↥(O.Cycle1 R) :=
  (O.Boundary1 R).comap (O.Cycle1 R).subtype

/-- Definitional unfolding of `Origami.Boundary1InCycle1`. -/
lemma Boundary1InCycle1_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Boundary1InCycle1 R = (O.Boundary1 R).comap (O.Cycle1 R).subtype := rfl

/-- Membership characterization for `Origami.Boundary1InCycle1`. -/
@[simp, grind =]
lemma mem_boundary1InCycle1_iff (O : Origami Sq) (R : Type*) [CommRing R] (z : O.Cycle1 R) :
    z ∈ O.Boundary1InCycle1 R ↔ (z : O.Chain1 R) ∈ O.Boundary1 R := Iff.rfl

/-- Cellular first homology $R$-module $H_1(O; R) := Z_1(O; R) / B_1(O; R)$ of an origami $O$. -/
def Homology1 (O : Origami Sq) (R : Type*) [CommRing R] : Type _ :=
  ↥(O.Cycle1 R) ⧸ O.Boundary1InCycle1 R

/-- Definitional unfolding of `Origami.Homology1`. -/
lemma Homology1_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Homology1 R = (↥(O.Cycle1 R) ⧸ O.Boundary1InCycle1 R) := rfl

/-- Additive commutative group structure on `O.Homology1 R`. -/
noncomputable instance instAddCommGroupHomology1 (O : Origami Sq) (R : Type*) [CommRing R] :
    AddCommGroup (O.Homology1 R) :=
  Submodule.Quotient.addCommGroup (O.Boundary1InCycle1 R)

/-- $R$-module structure on `O.Homology1 R`. -/
noncomputable instance instModuleHomology1 (O : Origami Sq) (R : Type*) [CommRing R] :
    Module R (O.Homology1 R) :=
  Submodule.Quotient.module (O.Boundary1InCycle1 R)

/-- Canonical quotient map $Z_1(O; R) \to_R H_1(O; R)$ sending a $1$-cycle to its homology class. -/
noncomputable def homologyMk (O : Origami Sq) (R : Type*) [CommRing R] :
    O.Cycle1 R →ₗ[R] O.Homology1 R :=
  Submodule.mkQ (O.Boundary1InCycle1 R)

/-- Definitional unfolding of `Origami.homologyMk`. -/
lemma homologyMk_def (O : Origami Sq) (R : Type*) [CommRing R] :
    O.homologyMk R = Submodule.mkQ (O.Boundary1InCycle1 R) := rfl

/-- Surjectivity of `O.homologyMk R`. -/
theorem surjective_homologyMk (O : Origami Sq) (R : Type*) [CommRing R] :
    Function.Surjective (O.homologyMk R) :=
  Submodule.mkQ_surjective (O.Boundary1InCycle1 R)

/-- Over any field $K$ on a finite square set `Sq`, `O.Homology1 K` is finite-dimensional. -/
instance instModuleFiniteHomology1 [Finite Sq] (O : Origami Sq) (K : Type*) [Field K] :
    Module.Finite K (O.Homology1 K) :=
  Module.Finite.of_surjective (O.homologyMk K) (O.surjective_homologyMk K)

/-- Over any field $K$, `O.Homology1 K` is a free $K$-module. -/
instance instModuleFreeHomology1 (O : Origami Sq) (K : Type*) [Field K] :
    Module.Free K (O.Homology1 K) :=
  Module.Free.of_divisionRing K (O.Homology1 K)

/-- Kernel of `O.homologyMk R` equals `(O.Boundary1 R).comap (O.Cycle1 R).subtype`. -/
@[simp, grind =]
theorem ker_homologyMk (O : Origami Sq) (R : Type*) [CommRing R] :
    LinearMap.ker (O.homologyMk R) = (O.Boundary1 R).comap (O.Cycle1 R).subtype :=
  Submodule.ker_mkQ (O.Boundary1InCycle1 R)

/-- A $1$-cycle represents zero in $H_1(O; R)$ iff it lies in the image of `O.boundary2 R`. -/
@[simp, grind =]
lemma homologyMk_eq_zero_iff (O : Origami Sq) (R : Type*) [CommRing R] (z : O.Cycle1 R) :
    O.homologyMk R z = 0 ↔ ∃ w : O.Chain2 R, O.boundary2 R w = (z : O.Chain1 R) :=
  Submodule.Quotient.mk_eq_zero _

/-- Two $1$-cycles represent the same class in $H_1(O; R)$ iff their difference is a $1$-boundary.
-/
lemma homologyMk_eq_iff (O : Origami Sq) (R : Type*) [CommRing R] (z₁ z₂ : O.Cycle1 R) :
    O.homologyMk R z₁ = O.homologyMk R z₂ ↔
      ∃ w : O.Chain2 R, O.boundary2 R w = (z₁ : O.Chain1 R) - (z₂ : O.Chain1 R) := by
  rw [← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff, Submodule.coe_sub]

/-- Universal quotient lift out of `O.Homology1 R` for any $R$-linear map on `O.Cycle1 R` vanishing
on $1$-boundaries. -/
noncomputable def homologyLift (O : Origami Sq) (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (f : O.Cycle1 R →ₗ[R] M)
    (hf : ∀ w : O.Chain2 R, f ⟨O.boundary2 R w, O.boundary1_boundary2_apply R w⟩ = 0) :
    O.Homology1 R →ₗ[R] M :=
  Submodule.liftQ (O.Boundary1InCycle1 R) f (by rintro ⟨x, hx⟩ ⟨w, rfl⟩; exact hf w)

/-- Definitional unfolding of `Origami.homologyLift`. -/
lemma homologyLift_def (O : Origami Sq) (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (f : O.Cycle1 R →ₗ[R] M)
    (hf : ∀ w : O.Chain2 R, f ⟨O.boundary2 R w, O.boundary1_boundary2_apply R w⟩ = 0) :
    O.homologyLift R f hf =
      Submodule.liftQ (O.Boundary1InCycle1 R) f (by rintro ⟨x, hx⟩ ⟨w, rfl⟩; exact hf w) := rfl

/-- Evaluation of `Origami.homologyLift` on a homology class `O.homologyMk R z`. -/
@[simp, grind =]
lemma homologyLift_homologyMk (O : Origami Sq) (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (f : O.Cycle1 R →ₗ[R] M)
    (hf : ∀ w : O.Chain2 R, f ⟨O.boundary2 R w, O.boundary1_boundary2_apply R w⟩ = 0)
    (z : O.Cycle1 R) :
    O.homologyLift R f hf (O.homologyMk R z) = f z := rfl

/-- Extensionality for $R$-linear maps out of `O.Homology1 R` via values on `O.homologyMk R`. -/
@[ext]
lemma homology_hom_ext (O : Origami Sq) (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {g₁ g₂ : O.Homology1 R →ₗ[R] M}
    (h : ∀ z : O.Cycle1 R, g₁ (O.homologyMk R z) = g₂ (O.homologyMk R z)) :
    g₁ = g₂ := by
  ext α; obtain ⟨z, rfl⟩ := O.surjective_homologyMk R α; exact h z

end BoundariesAndFirstHomology

section TrivialHomologyAndBettiRanks

/-- The first cellular boundary operator vanishes on `Origami.trivial`. -/
@[simp, grind =]
lemma boundary1_trivial (R : Type*) [CommRing R] : trivial.boundary1 R = 0 := by
  refine Finsupp.lhom_ext' fun ⟨⟨⟩, i⟩ ↦ LinearMap.ext fun r ↦ ?_
  fin_cases i <;> simp

/-- The second cellular boundary operator vanishes on `Origami.trivial`. -/
@[simp, grind =]
lemma boundary2_trivial (R : Type*) [CommRing R] : trivial.boundary2 R = 0 := by
  refine Finsupp.lhom_ext' fun v ↦ LinearMap.ext fun r ↦ ?_
  obtain ⟨⟨⟩, rfl⟩ := trivial.vertexMk_surjective v
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary2_single,
    vertexBoundaryChain_vertexMk, vertexRamification_trivial, pow_one, LinearMap.zero_comp,
    LinearMap.zero_apply]
  have hzero : trivial.schreierChain R cornerWord () = 0 := by
    rw [cornerWord_def, schreierChain_mul, schreierChain_mul, schreierChain_mul,
      schreierChain_inv, schreierChain_inv]
    simp only [PUnit.eq_punit, schreierChain_of]; abel
  rw [hzero, smul_zero]

/-- Explicit $R$-linear isomorphism $H_1(E; R) \simeq_R (\mathrm{Fin}\,2 \to R)$ on the trivial
one-square torus origami `Origami.trivial`. -/
noncomputable def homology1TrivialEquiv (R : Type*) [CommRing R] :
    trivial.Homology1 R ≃ₗ[R] (Fin 2 → R) :=
  LinearEquiv.ofLinearMap
    (trivial.homologyLift R
      ((LinearMap.pi fun i : Fin 2 ↦ Finsupp.lapply (R := R) ((), i)).comp
        (trivial.Cycle1 R).subtype)
      fun w ↦ funext fun i ↦ by simp)
    ((trivial.homologyMk R).comp
      (LinearMap.codRestrict (σ₁₂ := RingHom.id R) (trivial.Cycle1 R)
        ((Finsupp.lsingle (R := R) ((), (0 : Fin 2))).comp
            (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) (0 : Fin 2)) +
          (Finsupp.lsingle (R := R) ((), (1 : Fin 2))).comp
            (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) (1 : Fin 2)))
        fun u ↦ by simp))
    (LinearMap.ext fun u ↦ funext fun i ↦ by fin_cases i <;> simp)
    (trivial.homology_hom_ext R fun z ↦ by
      simp only [LinearMap.comp_apply, homologyLift_homologyMk, LinearMap.id_apply]
      congr 1
      ext ⟨⟨⟩, i⟩
      fin_cases i <;> simp)

/-- Definitional unfolding of the forward map of `Origami.homology1TrivialEquiv`. -/
lemma homology1TrivialEquiv_def (R : Type*) [CommRing R] :
    (homology1TrivialEquiv R).toLinearMap =
      trivial.homologyLift R
        ((LinearMap.pi fun i : Fin 2 ↦ Finsupp.lapply (R := R) ((), i)).comp
          (trivial.Cycle1 R).subtype)
        (fun w ↦ funext fun i ↦ by simp) := rfl

/-- Evaluation of `Origami.homology1TrivialEquiv` on a homology class `trivial.homologyMk R z`. -/
@[simp, grind =]
lemma homology1TrivialEquiv_homologyMk (R : Type*) [CommRing R] (z : trivial.Cycle1 R)
    (i : Fin 2) :
    homology1TrivialEquiv R (trivial.homologyMk R z) i = z.1 ((), i) := rfl

/-- Evaluation of the inverse of `Origami.homology1TrivialEquiv` on a pair `u : Fin 2 → R`. -/
@[simp, grind =]
lemma homology1TrivialEquiv_symm_apply (R : Type*) [CommRing R] (u : Fin 2 → R) :
    (homology1TrivialEquiv R).symm u =
      trivial.homologyMk R
        ⟨Finsupp.single ((), 0) (u 0) + Finsupp.single ((), 1) (u 1), by simp⟩ := rfl

/-- Over any field $K$, $\dim_K H_1(E; K) = 2$. -/
@[simp, grind =]
theorem finrank_homology1_trivial (K : Type*) [Field K] :
    Module.finrank K (trivial.Homology1 K) = 2 := by
  rw [(homology1TrivialEquiv K).finrank_eq, Module.finrank_fin_fun]

/-- Four-edge expansion of `O.schreierChain R cornerWord s` around a single square `s`. -/
lemma schreierChain_cornerWord {Sq : Type*} (O : Origami Sq) (R : Type*) [CommRing R] (s : Sq) :
    O.schreierChain R cornerWord s =
      Finsupp.single (s, 1) 1 + Finsupp.single (O.σb s, 0) 1 -
        Finsupp.single (O.σa (O.cornerPerm s), 1) 1 - Finsupp.single (O.cornerPerm s, 0) 1 := by
  rw [cornerWord_def, schreierChain_mul, schreierChain_mul, schreierChain_mul,
    schreierChain_inv, schreierChain_inv]
  simp only [map_inv, freeMonodromyHom_of_zero, freeMonodromyHom_of_one, schreierChain_of]
  have hc1 : O.σb⁻¹ (O.σa (O.σb s)) = O.σa (O.cornerPerm s) := by simp [cornerPerm_apply]
  have hc2 : O.σa⁻¹ (O.σa (O.cornerPerm s)) = O.cornerPerm s := O.σa.symm_apply_apply _
  rw [hc1, hc2]
  abel

/-- Whenever the vertex orbit $\{t \in \mathrm{Sq} \mid [t]_O = v\}$ of $v \in V(O)$ is finite,
`O.vertexBoundaryChain R v` equals the four-edge sum
$\sum_{t \in v} (e_{t, 1} + e_{\sigma_b(t), 0} - e_{\sigma_a(t), 1} - e_{t, 0})$. -/
theorem vertexBoundaryChain_eq_sum_of_finite {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] {v : O.Vertices} (hv : {t : Sq | O.vertexMk t = v}.Finite) :
    O.vertexBoundaryChain R v =
      ∑ t ∈ hv.toFinset,
        (Finsupp.single (t, 1) 1 + Finsupp.single (O.σb t, 0) 1 -
          Finsupp.single (O.σa t, 1) 1 - Finsupp.single (t, 0) 1) := by
  classical
  obtain ⟨s, hs⟩ := O.vertexMk_surjective v
  set m := Function.minimalPeriod O.cornerPerm s with hm_def
  have hm_pos : 0 < m := by
    have hnot_inj : ¬ Function.Injective (fun n : ℕ ↦ (O.cornerPerm ^ n) s) := fun hinj ↦
      (Set.infinite_range_of_injective hinj) (hv.subset fun t ⟨n, hn⟩ ↦ by
        simp only [Set.mem_ofPred_eq, ← hn, ← hs]
        exact (O.vertexMk_eq_iff _ _).mpr ⟨-n, by simp⟩)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨n₁, n₂, heq, hne⟩
    have hdvd : (m : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
      rw [← O.cornerPerm.zpow_eq_zpow_iff_minimalPeriod_dvd, zpow_natCast, zpow_natCast]
      exact heq
    rcases eq_or_ne m 0 with hm0 | hm_ne
    · rw [hm0] at hdvd; norm_num at hdvd; omega
    · exact Nat.pos_of_ne_zero hm_ne
  have hbij : Finset.image (fun k : ℕ ↦ (O.cornerPerm ^ k) s) (Finset.range m) = hv.toFinset := by
    ext t
    simp only [Finset.mem_image, Finset.mem_range, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ hs ▸ (O.vertexMk_eq_iff _ _).mpr ⟨-k, by simp⟩, fun ht ↦ ?_⟩
    rcases (O.vertexMk_eq_iff s t).mp (hs.trans ht.symm) with ⟨z, rfl⟩
    have hm_posZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
    have hr0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hm_posZ)
    have hrm : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_posZ
    have hdiv := Int.emod_add_mul_ediv z (m : ℤ)
    lift (z % (m : ℤ)) to ℕ using hr0 with r hr
    refine ⟨r, by omega, ?_⟩
    rw [← zpow_natCast, O.cornerPerm.zpow_eq_zpow_iff_minimalPeriod_dvd, ← hm_def]
    exact ⟨-(z / (m : ℤ)), by rw [Int.mul_neg]; omega⟩
  have hinj : Set.InjOn (fun k : ℕ ↦ (O.cornerPerm ^ k) s) (Finset.range m) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hdvd : (m : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
      rw [← O.cornerPerm.zpow_eq_zpow_iff_minimalPeriod_dvd, zpow_natCast, zpow_natCast]
      exact heq
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  have hv_eq : O.vertexBoundaryChain R v = O.schreierChain R (cornerWord ^ m) s := by
    rw [← hs, vertexBoundaryChain_vertexMk, vertexRamification_vertexMk]
  rw [hv_eq, schreierChain_pow, freeMonodromyHom_cornerWord, ← Finset.sum_image hinj, hbij]
  simp_rw [O.schreierChain_cornerWord R, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have hperm : ∀ f : Sq → O.Chain1 R,
      ∑ t ∈ hv.toFinset, f (O.cornerPerm t) = ∑ t ∈ hv.toFinset, f t := fun f ↦
    Finset.sum_bij (fun t _ ↦ O.cornerPerm t)
      (fun t ht ↦ by simpa [O.vertexMk_cornerPerm_apply] using ht)
      (fun _ _ _ _ h ↦ O.cornerPerm.injective h)
      (fun t ht ↦ ⟨O.cornerPerm⁻¹ t, by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht ⊢
        rw [← ht, ← O.vertexMk_cornerPerm_apply (O.cornerPerm⁻¹ t), Equiv.Perm.inv_def,
          O.cornerPerm.apply_symm_apply], O.cornerPerm.apply_symm_apply t⟩)
      (fun _ _ ↦ rfl)
  rw [hperm (fun t ↦ Finsupp.single (O.σa t, 1) (1 : R)),
    hperm (fun t ↦ Finsupp.single (t, 0) (1 : R))]

/-- Filtered finite-sum formula for `Origami.vertexBoundaryChain` when `Sq` is a `Fintype`. -/
lemma vertexBoundaryChain_eq_sum_filter {Sq : Type*} [Fintype Sq] (O : Origami Sq)
    [DecidableEq O.Vertices] (R : Type*) [CommRing R] (v : O.Vertices) :
    O.vertexBoundaryChain R v =
      ∑ t ∈ Finset.univ.filter (fun t ↦ O.vertexMk t = v),
        (Finsupp.single (t, 1) 1 + Finsupp.single (O.σb t, 0) 1 -
          Finsupp.single (O.σa t, 1) 1 - Finsupp.single (t, 0) 1) := by
  have hv : {t : Sq | O.vertexMk t = v}.Finite := Set.toFinite _
  rw [O.vertexBoundaryChain_eq_sum_of_finite R hv]
  congr 1; ext t; simp

/-- Horizontal-edge coordinate formula for `Origami.boundary2` on a finite square set `Sq`. -/
lemma boundary2_apply_zero {Sq : Type*} [Finite Sq] (O : Origami Sq) (R : Type*) [CommRing R]
    (w : O.Chain2 R) (t : Sq) :
    O.boundary2 R w (t, 0) = w (O.vertexMk (O.σb⁻¹ t)) - w (O.vertexMk t) := by
  cases nonempty_fintype Sq
  classical
  have hlin : (Finsupp.lapply (R := R) (t, 0)).comp (O.boundary2 R) =
      Finsupp.lapply (R := R) (O.vertexMk (O.σb⁻¹ t)) -
        Finsupp.lapply (R := R) (O.vertexMk t) := by
    refine Finsupp.lhom_ext' fun v ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary2_single, map_smul,
      Finsupp.lapply_apply, LinearMap.sub_apply, Finsupp.single_apply, smul_eq_mul]
    rw [O.vertexBoundaryChain_eq_sum_filter R v, Finsupp.finsetSum_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, one_ne_zero, and_false, and_true, ↓reduceIte, zero_add, sub_zero]
    rw [Finset.sum_sub_distrib]
    have heq : ∀ x : Sq, (O.σb x = t) ↔ (x = O.σb⁻¹ t) := fun x ↦
      ⟨fun h ↦ h ▸ (O.σb.symm_apply_apply x).symm, fun h ↦ h ▸ O.σb.apply_symm_apply t⟩
    simp_rw [heq]
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv1 : v = O.vertexMk (O.σb⁻¹ t) <;> by_cases hv2 : v = O.vertexMk t <;>
      simp [hv1, hv2, eq_comm, mul_sub]
  exact LinearMap.congr_fun hlin w

/-- Vertical-edge coordinate formula for `Origami.boundary2` on a finite square set `Sq`. -/
lemma boundary2_apply_one {Sq : Type*} [Finite Sq] (O : Origami Sq) (R : Type*) [CommRing R]
    (w : O.Chain2 R) (t : Sq) :
    O.boundary2 R w (t, 1) = w (O.vertexMk t) - w (O.vertexMk (O.σa⁻¹ t)) := by
  cases nonempty_fintype Sq
  classical
  have hlin : (Finsupp.lapply (R := R) (t, 1)).comp (O.boundary2 R) =
      Finsupp.lapply (R := R) (O.vertexMk t) -
        Finsupp.lapply (R := R) (O.vertexMk (O.σa⁻¹ t)) := by
    refine Finsupp.lhom_ext' fun v ↦ LinearMap.ext fun r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary2_single, map_smul,
      Finsupp.lapply_apply, LinearMap.sub_apply, Finsupp.single_apply, smul_eq_mul]
    rw [O.vertexBoundaryChain_eq_sum_filter R v, Finsupp.finsetSum_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, zero_ne_one, and_false, and_true, ↓reduceIte, add_zero, sub_zero]
    rw [Finset.sum_sub_distrib]
    have heq : ∀ x : Sq, (O.σa x = t) ↔ (x = O.σa⁻¹ t) := fun x ↦
      ⟨fun h ↦ h ▸ (O.σa.symm_apply_apply x).symm, fun h ↦ h ▸ O.σa.apply_symm_apply t⟩
    simp_rw [heq]
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv1 : v = O.vertexMk t <;> by_cases hv2 : v = O.vertexMk (O.σa⁻¹ t) <;>
      simp [hv1, hv2, eq_comm, mul_sub]
  exact LinearMap.congr_fun hlin w

private noncomputable def chain0Augmentation {Sq : Type*} (O : Origami Sq) (R : Type*)
    [CommRing R] : O.Chain0 R →ₗ[R] R :=
  Finsupp.linearCombination R (Function.const Sq (1 : R))

/-- For a connected finite origami $O$ over any field $K$,
$\dim_K Z_1(O; K) = |\mathrm{Sq}| + 1$. -/
theorem finrank_cycle1 {Sq : Type*} [Fintype Sq] {O : Origami Sq} (K : Type*) [Field K]
    (hconn : O.IsConnected) :
    Module.finrank K (O.Cycle1 K) = Fintype.card Sq + 1 := by
  classical
  obtain ⟨s₀⟩ := hconn.nonempty
  let aug := chain0Augmentation O K
  have haug_surj : Function.Surjective aug := fun c ↦
    ⟨Finsupp.single s₀ c, by simp [aug, chain0Augmentation]⟩
  have hrange_eq : LinearMap.range (O.boundary1 K) = LinearMap.ker aug := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      refine Finsupp.lhom_ext' fun ⟨s, i⟩ ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary1_single, map_sub,
        aug, chain0Augmentation, Finsupp.linearCombination_single, Function.const_apply,
        smul_eq_mul, mul_one, sub_self, LinearMap.zero_apply]
    · intro u hu
      rw [LinearMap.mem_ker] at hu
      have hsum : ∑ s : Sq, u s = 0 := by
        have h1 : aug u = u.sum fun _ r ↦ r * 1 := rfl
        rw [h1, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hu
        simpa using hu
      have hreach : ∀ s : Sq, ∃ w : FreeGroup (Fin 2), O.freeMonodromyHom w s₀ = s := fun s ↦ by
        obtain ⟨g, hg, hgs⟩ := hconn.exists_monodromy_apply s₀ s
        rw [← O.range_freeMonodromyHom] at hg
        rcases hg with ⟨w, rfl⟩
        exact ⟨w, hgs⟩
      choose w hw using hreach
      refine ⟨∑ s : Sq, u s • O.schreierChain K (w s) s₀, ?_⟩
      rw [map_sum]
      simp_rw [map_smul, O.boundary1_schreierChain K, hw, smul_sub, Finsupp.smul_single',
        mul_one, Finset.sum_sub_distrib, ← Finsupp.single_finsetSum, hsum,
        Finsupp.single_zero, sub_zero]
      exact Finsupp.univ_sum_single u
  have hfin0 : Module.finrank K (O.Chain0 K) = Fintype.card Sq :=
    (Finsupp.linearEquivFunOnFinite K K Sq).finrank_eq.trans (Module.finrank_fintype_fun_eq_card K)
  have hfin1 : Module.finrank K (O.Chain1 K) = 2 * Fintype.card Sq := by
    rw [(Finsupp.linearEquivFunOnFinite K K (Sq × Fin 2)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have haug_rk := LinearMap.finrank_range_add_finrank_ker aug
  rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top, Module.finrank_self, hfin0] at haug_rk
  have hb1_rk := LinearMap.finrank_range_add_finrank_ker (O.boundary1 K)
  rw [hrange_eq, ← Cycle1_def, hfin1] at hb1_rk
  have hpos : 0 < Fintype.card Sq := Fintype.card_pos_iff.mpr ⟨s₀⟩
  omega

/-- For a connected finite origami $O$ over any field $K$,
$\dim_K B_1(O; K) = |V(O)| - 1$. -/
theorem finrank_boundary1 {Sq : Type*} [Finite Sq] {O : Origami Sq} (K : Type*) [Field K]
    (hconn : O.IsConnected) :
    Module.finrank K (O.Boundary1 K) = Fintype.card O.Vertices - 1 := by
  cases nonempty_fintype Sq
  classical
  obtain ⟨s₀⟩ := hconn.nonempty
  let c : O.Chain2 K := ∑ v : O.Vertices, Finsupp.single v 1
  have hc_apply : ∀ v : O.Vertices, c v = 1 := fun v ↦ by
    simp [c, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hc_ne : c ≠ 0 :=
    fun h0 ↦ one_ne_zero ((hc_apply (O.vertexMk s₀)).symm.trans (by simp [h0]))
  have hker_eq : LinearMap.ker (O.boundary2 K) = Submodule.span K {c} := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have hinv_a : ∀ s : Sq, w (O.vertexMk (O.σa s)) = w (O.vertexMk s) := fun s ↦ by
        have h1 := O.boundary2_apply_one K w (O.σa s)
        rw [hw, Finsupp.zero_apply, Equiv.Perm.inv_def, O.σa.symm_apply_apply] at h1
        exact sub_eq_zero.mp h1.symm
      have hinv_b : ∀ s : Sq, w (O.vertexMk (O.σb s)) = w (O.vertexMk s) := fun s ↦ by
        have h0 := O.boundary2_apply_zero K w (O.σb s)
        rw [hw, Finsupp.zero_apply, Equiv.Perm.inv_def, O.σb.symm_apply_apply] at h0
        exact (sub_eq_zero.mp h0.symm).symm
      have hinv_g : ∀ g ∈ O.monodromySubgroup, ∀ s : Sq,
          w (O.vertexMk (g s)) = w (O.vertexMk s) := fun g hg ↦ by
        rw [monodromySubgroup_def] at hg
        induction hg using Subgroup.closure_induction with
        | mem x hx => rcases hx with rfl | rfl; exacts [hinv_a, hinv_b]
        | one => intro s; rfl
        | mul x y _ _ ihx ihy => intro s; rw [Equiv.Perm.mul_apply, ihx, ihy]
        | inv x _ ihx => intro s; simpa using (ihx (x⁻¹ s)).symm
      refine ⟨w (O.vertexMk s₀), ?_⟩
      ext v
      obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
      obtain ⟨g, hg, rfl⟩ := hconn.exists_monodromy_apply s₀ s
      simp only [Finsupp.coe_smul, Pi.smul_apply, hc_apply, smul_eq_mul, mul_one]
      exact (hinv_g g hg s₀).symm
    · rintro ⟨r, rfl⟩
      rw [map_smul]
      suffices O.boundary2 K c = 0 by rw [this, smul_zero]
      ext ⟨t, i⟩
      fin_cases i
      · simp [O.boundary2_apply_zero, hc_apply]
      · simp [O.boundary2_apply_one, hc_apply]
  have hfin2 : Module.finrank K (O.Chain2 K) = Fintype.card O.Vertices := by
    rw [(Finsupp.linearEquivFunOnFinite K K O.Vertices).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hb2_rk := LinearMap.finrank_range_add_finrank_ker (O.boundary2 K)
  rw [← Boundary1_def, hker_eq, finrank_span_singleton hc_ne, hfin2] at hb2_rk
  omega

/-- First Betti rank theorem: for any finite connected origami $O$ over any field $K$,
$\dim_K H_1(O; K) = 2 g(O)$. -/
theorem finrank_homology1 {Sq : Type*} [Fintype Sq] {O : Origami Sq} (K : Type*) [Field K]
    (hconn : O.IsConnected) :
    Module.finrank K (O.Homology1 K) = 2 * O.genus := by
  obtain ⟨s₀⟩ := hconn.nonempty
  have : Nonempty Sq := ⟨s₀⟩
  let eB : O.Boundary1InCycle1 K ≃ₗ[K] O.Boundary1 K :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, O.Boundary1_le_Cycle1 K y.2⟩, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hquot : Module.finrank K (O.Homology1 K) + Module.finrank K (O.Boundary1InCycle1 K) =
      Module.finrank K (O.Cycle1 K) :=
    Submodule.finrank_quotient_add_finrank (O.Boundary1InCycle1 K)
  rw [eB.finrank_eq, O.finrank_cycle1 K hconn, O.finrank_boundary1 K hconn] at hquot
  have hg := O.two_mul_genus
  have hv_pos : 0 < Fintype.card O.Vertices := Fintype.card_pos_iff.mpr ⟨O.vertexMk s₀⟩
  have hv_le := O.card_vertices_le_card
  omega

end TrivialHomologyAndBettiRanks

end Origami

end Dynamics
