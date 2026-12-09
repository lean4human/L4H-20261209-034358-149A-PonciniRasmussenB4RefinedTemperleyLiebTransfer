import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Interval
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Polynomial.Chebyshev

open scoped BigOperators
open Polynomial

abbrev PonciniRasmussenB4.K := RatFunc ℂ

open PonciniRasmussenB4

noncomputable def PonciniRasmussenB4.beta : K := (Polynomial.X : Polynomial ℂ)

-- Layer 0 is the top boundary and layer 1 is the bottom boundary.
abbrev PonciniRasmussenB4.Boundary (n : ℕ) := Fin 2 × Fin n
abbrev PonciniRasmussenB4.Diagram (n : ℕ) := Boundary n → Boundary n

-- Coordinates are indexed by all boundary maps. Each tangle contributes
-- only at the map pairing its two endpoints on every open component.
noncomputable def PonciniRasmussenB4.tangleCoefficient {n m : ℕ} (outer : Boundary n → Fin m × Fin n)
    (edge : (Fin m × Fin n) → (Fin m × Fin n) → Prop) (d : Diagram n) : K := by
  classical
  let connected := Relation.EqvGen edge
  let index := fun v : Fin m × Fin n => v.1.val * n + v.2.val
  exact if ∀ a b, connected (outer a) (outer b) ↔ a = b ∨ d a = b then
    beta ^ ((Finset.univ.filter fun v =>
      (∀ a, ¬ connected v (outer a)) ∧
      (∀ w, connected v w → index v ≤ index w)).card)
  else 0

def PonciniRasmussenB4.unitDiagram {n : ℕ} (a : Boundary n) : Boundary n :=
  (if a.1 = 0 then 1 else 0, a.2)

noncomputable def PonciniRasmussenB4.unitCoefficient {n : ℕ} (d : Diagram n) : K := by
  classical
  exact if d = unitDiagram then 1 else 0

-- Stack two diagrams, identifying the first diagram's bottom boundary
-- with the second diagram's top boundary.
def PonciniRasmussenB4.stackTop {n : ℕ} (a : Boundary n) : Fin 3 × Fin n :=
  (if a.1 = 0 then 0 else 1, a.2)

def PonciniRasmussenB4.stackBottom {n : ℕ} (a : Boundary n) : Fin 3 × Fin n :=
  (if a.1 = 0 then 1 else 2, a.2)

def PonciniRasmussenB4.stackOuter {n : ℕ} (a : Boundary n) : Fin 3 × Fin n :=
  (if a.1 = 0 then 0 else 2, a.2)

noncomputable def PonciniRasmussenB4.stackCoefficient {n : ℕ} (a b d : Diagram n) : K :=
  tangleCoefficient stackOuter
    (fun v w =>
      (∃ p, v = stackTop p ∧ w = stackTop (a p)) ∨
      (∃ p, v = stackBottom p ∧ w = stackBottom (b p))) d

-- Ports 0,1,2,3 are N,E,S,W in the upper row, and ports
-- 4,5,6,7 are N,E,S,W in the lower row.
def PonciniRasmussenB4.transferOuter {n : ℕ} (a : Boundary n) : Fin 8 × Fin n :=
  (if a.1 = 0 then 0 else 6, a.2)

def PonciniRasmussenB4.transferEdge {n : ℕ} (choice : Fin n → Bool × Bool) :
    (Fin 8 × Fin n) → (Fin 8 × Fin n) → Prop :=
  fun v w =>
    (∃ i, v = (2, i) ∧ w = (4, i)) ∨
    (v.2.val + 1 = w.2.val ∧
      ((v.1 = 1 ∧ w.1 = 3) ∨ (v.1 = 5 ∧ w.1 = 7))) ∨
    (v.2 = w.2 ∧ v.2.val = 0 ∧ v.1 = 3 ∧ w.1 = 7) ∨
    (v.2 = w.2 ∧ v.2.val + 1 = n ∧ v.1 = 1 ∧ w.1 = 5) ∨
    (∃ i,
      (let upper : List (Fin 8 × Fin 8) :=
         if (choice i).1 then [(0, 1), (3, 2)] else [(0, 3), (1, 2)]
       let lower : List (Fin 8 × Fin 8) :=
         if (choice i).2 then [(4, 7), (5, 6)] else [(4, 5), (7, 6)]
       v.2 = i ∧ w.2 = i ∧ (v.1, w.1) ∈ upper ++ lower))

def PonciniRasmussenB4.weightedTiles {n : ℕ} (choice : Fin n → Bool × Bool) : ℕ :=
  ∑ i, ((if (choice i).1 then 1 else 0) + (if (choice i).2 then 1 else 0))

-- Equation (4.38), with one term for each state of the double row (4.27).
noncomputable def PonciniRasmussenB4.transferCoeff {n : ℕ} (j : ℕ) (d : Diagram n) : K :=
  ∑ choice : Fin n → Bool × Bool,
    if weightedTiles choice = j then tangleCoefficient transferOuter (transferEdge choice) d
    else 0

noncomputable def PonciniRasmussenB4.halfVariable : Polynomial K := C (1 / 2 : K) * X

-- Equation (4.39), using reciprocity of the double row.
noncomputable def PonciniRasmussenB4.reducedTransfer {n : ℕ} (d : Diagram n) : Polynomial K :=
  C (transferCoeff n d) +
    ∑ j ∈ Finset.Icc 1 n,
      C (2 * transferCoeff (n - j) d) * (Polynomial.Chebyshev.T K (j : ℤ)).comp halfVariable

noncomputable def PonciniRasmussenB4.scalarPart (n : ℕ) : Polynomial K :=
  C beta * (Polynomial.Chebyshev.U K (n : ℤ)).comp halfVariable +
    C 2 * (Polynomial.Chebyshev.U K ((n - 1 : ℕ) : ℤ)).comp halfVariable

noncomputable def PonciniRasmussenB4.factor : Polynomial K := C (beta ^ 2 + 4) + C (2 * beta) * X

-- By (4.45), the nonidentity part of reducedTransfer is divisible by factor.
-- The normalized quotient at x = -β/2 - 2/β is the Hamiltonian in (4.74).
noncomputable def PonciniRasmussenB4.residual {n : ℕ} (d : Diagram n) : Polynomial K :=
  reducedTransfer d - scalarPart n * C (unitCoefficient d)

noncomputable def PonciniRasmussenB4.hamiltonian {n : ℕ} (d : Diagram n) : K :=
  (residual d).derivative.eval (-beta / 2 - 2 / beta) / (2 * beta)

noncomputable def PonciniRasmussenB4.hPower (n : ℕ) : ℕ → Diagram n → K
  | 0 => unitCoefficient
  | j + 1 => fun d =>
      ∑ a : Diagram n, ∑ b : Diagram n, hPower n j a * hamiltonian b * stackCoefficient a b d

abbrev PonciniRasmussenB4.Numerators (n : ℕ) :=
  Fin (n.choose (n / 2) - 1) → Fin (n - 1) → Polynomial ℂ

-- Joint normalization of the denominator and all numerator coefficients.
-- The powers are indexed by i+1 and the x degrees by k.
def PonciniRasmussenB4.refinedDecomposition (n : ℕ) (data : Polynomial ℂ × Numerators n) : Prop :=
  data.1.Monic ∧
  (∀ z : ℂ, data.1.eval z = 0 → ∃ i k, (data.2 i k).eval z ≠ 0) ∧
  ∀ d : Diagram n,
    C (data.1 : K) * residual d =
      factor * ∑ i : Fin (n.choose (n / 2) - 1), ∑ k : Fin (n - 1),
        monomial k.val ((data.2 i k : K) * hPower n (i.val + 1) d)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃! data, PonciniRasmussenB4.refinedDecomposition n data
