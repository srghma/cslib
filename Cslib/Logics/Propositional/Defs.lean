/-
Copyright (c) 2025 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Cslib.Foundations.Logic.Operators

/-! # Propositions and theories

## Main definitions

- `Proposition` : the type of propositions over a given type of atom.
- `IsIntuitionistic` : an inference system on `Proposition Atom` is intuitionistic if it
derives the principle of explosion.
- `IsClassical` : an inference is classical if it derives double negation elimination.
- `Proposition.subst` : replace `atom x` in a `A : Proposition Atom` with `f x`, for a function
  `f : Atom → Proposition Atom'`. This induces a monad structure on `Proposition`, with
  `pure := Proposition.atom`.

## Notation

We instantiate the notation classes `HasAnd`, `HasOr`, `HasImpl`, `HasNot`, `Bot` and `Top` for
`Proposition Atom` to give access to, respectively, the notations `∧, ∨, →`, `¬`, `⊥` and `⊤` for
propositional connectives.

## References

* [J. Avigad, *Mathematical Logic and Computation*][Avigad2022]
-/

@[expose] public section

universe u

variable {Atom : Type u} [DecidableEq Atom]

namespace Cslib.Logic.PL

/-- Propositions. -/
inductive Proposition (Atom : Type u) : Type u where
  /-- Propositional atoms -/
  | atom (x : Atom)
  /-- Falsum. -/
  | falsum
  /-- Conjunction -/
  | and (a b : Proposition Atom)
  /-- Disjunction -/
  | or (a b : Proposition Atom)
  /-- Implication -/
  | imp (a b : Proposition Atom)
deriving DecidableEq

instance instBotProposition : Bot (Proposition Atom) := ⟨.falsum⟩
/-- We view negation as a defined connective ¬A := A → ⊥ -/
abbrev Proposition.neg : Proposition Atom → Proposition Atom := (Proposition.imp · ⊥)

/-- A fixed choice of a derivable proposition (of course any two are equivalent). -/
abbrev Proposition.verum : Proposition Atom := imp ⊥ ⊥

instance instTopProposition : Top (Proposition Atom) := ⟨.verum⟩

instance : HasAnd (Proposition Atom) := ⟨.and⟩
instance : HasOr (Proposition Atom) := ⟨.or⟩
instance : HasImp (Proposition Atom) := ⟨.imp⟩
instance : HasNot (Proposition Atom) := ⟨.neg⟩

-- this is tagged with `membership` for autoParams mixing `A → ⊥` and `¬A`, is there a better way?
omit [DecidableEq Atom] in
@[grind =, scoped membership =]
lemma Proposition.not_eq (A : Proposition Atom) : (A → ⊥) = ¬ A := rfl

/-- Substitute each atom in a proposition for a proposition, possibly changing the atomic
language. -/
def Proposition.subst {Atom Atom' : Type*} (f : Atom → Proposition Atom') :
    Proposition Atom → Proposition Atom'
  | atom x => f x
  | falsum => falsum
  | and A B => (A.subst f) ∧ (B.subst f)
  | or A B => (A.subst f) ∨ (B.subst f)
  | imp A B => (A.subst f) → (B.subst f)

-- This is probably a lawful monad, but that doesn't seem to be important.
instance : Monad Proposition where
  pure := .atom
  bind A f := A.subst f

/-- The empty collection of axioms corresponds to intuitionistic propositional logic. -/
abbrev IPL (Atom : Type u) : Set (Proposition Atom) := ∅

/-- Classical logic adds double negation elimination. -/
abbrev CPL (Atom : Type u) : Set (Proposition Atom) := {¬¬A → A | A : Proposition Atom}

-- set_option pp.notation true in
-- #print CPL

-- fun Atom => {x | ∃ A, (¬¬A → A) = x}

-- fun (Atom : Type u) (x : Proposition Atom) =>
--   Exists (fun (A : Proposition Atom) =>
--     Eq (Proposition.imp (Proposition.not (Proposition.not A)) A) x)

omit [DecidableEq Atom] in
@[scoped membership .]
lemma dne_mem_cpl (A : Proposition Atom) : (¬¬A → A) ∈ CPL Atom := ⟨A, rfl⟩

/-- The axiom system consisting of instances of LEM. -/
def LEM (Atom : Type u) : Set (Proposition Atom) := {A ∨ ¬ A | A : Proposition Atom}

omit [DecidableEq Atom] in
@[scoped membership .]
lemma mem_lem (A : Proposition Atom) : (A ∨ ¬ A) ∈ LEM Atom := ⟨A, rfl⟩

/-- The axiom system consisting of instances of Peirce's law. -/
def Peirce (Atom : Type u) : Set (Proposition Atom) :=
  {((A → B) → A) → A | (A : Proposition Atom) (B : Proposition Atom)}

-- set_option pp.notation true in
-- #print Peirce -- {x | ∃ A B, (((A → B) → A) → A) = x}

-- Filtering / Specification form: {x∈X∣P(x)} ⟺ {y∣y∈{x∈X∣P(x)}}
-- Replacement / Image form: {f(x,y)∣x∈X,y∈Y} ⟺ {x∣∃a∈A,∃b∈B,x=f(a,b)}


-- ### 3. When are variables on the left vs. right? (Rule & Mnemonic)

-- To avoid confusion, look at the vertical bar `|` (read as **"such that"** or **"where"**):

-- $$\{\ \textbf{Element Shape}\ \mid\ \textbf{Conditions / Binders}\ \}$$

-- #### The Rule:
-- * **The LEFT side of `|` is ALWAYS the element in the set.**
-- * **The RIGHT side of `|` tells you how to get or restrict those elements.**

-- ---

-- #### Comparison of the two styles:

-- | Style | Syntax | Left of ∣ (Element) | Right of ∣ (Description) |
-- |---|---|---|---|
-- | **Condition Style** | `{ x : ℕ \| Even x }` | Just a variable `x` | A **predicate / condition** (`Even x`) |
-- | **Expression Style** | `{ 2 * n \| (n : ℕ) }` | A **formula / expression** (`2 * n`) | The **bound variables** (`(n : ℕ)`) |

-- ---

-- ### Mnemonics to remember:

-- #### 1. The Math Mnemonic: "Formula | Where"
-- Think of how mathematicians write sets on a blackboard:
-- > *"The set of all $2k$, where $k$ is an integer."*
-- > $$\{ 2k \mid k \in \mathbb{Z} \}$$

-- * **Left:** The formula producing elements ($2k$, or `((A → B) → A) → A`).
-- * **Right:** "Where does the data come from?" ($k \in \mathbb{Z}$, or `(A : Proposition Atom) (B : ...)`).


omit [DecidableEq Atom] in
@[scoped membership .]
lemma mem_peirce (A B : Proposition Atom) : (((A → B) → A) → A) ∈ Peirce Atom := ⟨A, B, rfl⟩

end Cslib.Logic.PL
