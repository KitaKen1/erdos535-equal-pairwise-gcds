#!/usr/bin/env python3
"""Generate the split source modules from the pinned OpenAI proof."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path


MODULE = "OAI.Computability.BorderVNP.DiagonalCalendarGuardedRegisteredPacket"
SOURCE_HASH = "58d0a5f05ba338b2fb58212644e6af551e2514274d6b08c471645d2e6faa6b51"
GUARD_MODULE = "OAI.Computability.BorderVNP.DiagonalGuardedPreparedColumn"
OWNED_BANK_MODULE = "OAI.Computability.BorderVNP.DiagonalPreparedOwnedJoin"
GUARD_HASH = "a7b9eb36bbe1fc7b4781b6349bc62378fc0b9afa170e3b2ee87b67a2c8dbfebe"
PARTS = {"Rule": "rule", "Receipt": "receipt", "Kept": "kept"}
OPTIONS = """set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false
"""


def guard_source(root: Path) -> str:
    path = root.joinpath(*GUARD_MODULE.split(".")).with_suffix(".lean")
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != GUARD_HASH:
        raise SystemExit("Unexpected source for the pinned OpenAI prepared column.")
    text = raw.decode("utf-8")
    start = text.index("def ChosenReader.GuardedPreparedColumn")
    end = text.index("/-- The packet on a checked decoder", start)
    header = text[:start]
    header = f"import {GUARD_MODULE}\nimport {OWNED_BANK_MODULE}\n" + header.split("\n", 1)[1]
    original = text[start:end]
    generalized = original.replace(
        "def ChosenReader.GuardedPreparedColumn",
        "def ChosenReader.GuardedPreparedColumnWithTeams",
        1,
    ).replace(
        "    (prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃",
        "    (teams : type_of% (BootedPinStart.supportedTeam l.id boot limit burst cap run))\n"
        "    (prep : JointBeforeCells teams ≃",
        1,
    ).replace(
        "    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run\n",
        "",
        1,
    ).replace(
        "      (∀ z : JointBeforeCells teams, let b :=",
        "      (∀ z : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run), let b :=",
        1,
    )
    signature = original.split(" : Prop :=", 1)[0].replace(
        "def ChosenReader.GuardedPreparedColumn",
        "theorem ChosenReader.guardedPreparedColumnWithTeams_atDefault",
        1,
    )
    bridge = signature + """ :
    reader.GuardedPreparedColumnWithTeams l A wire col boot limit burst cap run
      reserve groups capacity digits (BootedPinStart.supportedTeam l.id boot limit burst cap run) prep =
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits prep :=
  rfl

end Diagonal
end BorderVNP
end Computability
end OAI
"""
    owned_signature = generalized.split(" : Prop :=", 1)[0].replace(
        "def ChosenReader.GuardedPreparedColumnWithTeams",
        "theorem ChosenReader.guardedPreparedColumnWithOwnedBank",
        1,
    )
    owned = owned_signature + """
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (teams z.1 u).pub ((teams z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
    (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report)
        (c : Fin (cells f.2.1)), let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((teams z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)
    (guard : reader.GuardedPreparedColumnWithTeams l A wire col boot limit burst cap run reserve groups capacity digits teams prep) :
    type_of% (@guard (fun q => (c : Fin (cells q)) → Fin (size q c) → Bool)
      (PreparedOwned.join teams prep cells owner base table)
      (PreparedOwned.bank teams prep cells owner base table size width)) :=
  @guard (fun q => (c : Fin (cells q)) → Fin (size q c) → Bool)
    (PreparedOwned.join teams prep cells owner base table)
    (PreparedOwned.bank teams prep cells owner base table size width)

"""
    scope_end = bridge.index("end Diagonal")
    return header + generalized + bridge[:scope_end] + "open CellDispatch\n\n" + owned + bridge[scope_end:]


def install(root: Path) -> None:
    original = root.joinpath(*MODULE.split(".")).with_suffix(".lean")
    raw = original.read_bytes()
    if sha256(raw).hexdigest() != SOURCE_HASH:
        raise SystemExit("Unexpected source for the pinned OpenAI registered-packet theorem.")

    source, marker, _ = raw.decode().partition('local elab "registeredNativeReturn%"')
    assert marker
    source = source.replace(
        "private def registeredPacket : MetaM (Expr × Expr) := do",
        "def withRegisteredPacket {α : Type}\n"
        "    (check : Array Expr → Expr → Expr → Expr → Expr → MetaM α) : MetaM α := do",
    ).replace(
        "        let claim ← mkForallFVars args result\n"
        "        let proof ← mkLambdaFVars args combined\n"
        "        return ShareCommon.shareCommon' (claim, proof)",
        "        check args (mkAppN g actual) original kept result",
    )
    source += "end Diagonal\nend BorderVNP\nend Computability\nend OAI\n"

    def write(suffix: str, contents: str) -> None:
        dest = original.with_name(f"{original.stem}{suffix}.lean")
        dest.write_text(contents, encoding="utf-8")

    write("Guard", guard_source(root))
    write("Source", source)
    write("Parts", Path(__file__).with_name("Parts.lean").read_text(encoding="utf-8"))
    write(
        "GuardProof",
        f"import {MODULE}Parts\n\n{OPTIONS}\n"
        f"run_cmd Lean.Elab.Command.liftTermElabM <| Erdos535.OpenAIPacket.build .guard\n",
    )
    for suffix, part in PARTS.items():
        write(
            suffix,
            f"import {MODULE}GuardProof\n\n{OPTIONS}\n"
            f"run_cmd Lean.Elab.Command.liftTermElabM <| Erdos535.OpenAIPacket.build .{part}\n",
        )

    imports = "".join(f"import {MODULE}{part}\n" for part in PARTS)
    write("", imports + "\n" + OPTIONS + """
open Lean Elab Term

run_cmd Lean.Elab.Command.liftTermElabM <| Erdos535.OpenAIPacket.build .assemble

local elab "registeredGuardType%" : term =>
  return (← getConstInfo "Erdos535.OpenAIPacket._guarded".toName).type

local elab "registeredGuardProof%" : term =>
  return mkConst "Erdos535.OpenAIPacket._guarded".toName

namespace OAI.Computability.BorderVNP.Diagonal

private def registeredGuardStatement : Prop := registeredGuardType%

/-- The protected registered runs yield a completed packet with the original signed
column on the same raw pin, history, private assignment and native continuation. -/
theorem SignedCalendarAt.guardedRegisteredPacket : registeredGuardStatement := registeredGuardProof%

end OAI.Computability.BorderVNP.Diagonal
""")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path)
    install(parser.parse_args().lean_root)
