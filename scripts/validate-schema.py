#!/usr/bin/env python3
"""Check formalization.yaml against the published formalization.yaml JSON schema.

Usage: python3 scripts/validate-schema.py SCHEMA.json [formalization.yaml]

scripts/validate-formalization.rb, from Palomar's template, checks only the version, the
licence, the description and leftover TEMPLATE values. This checks every field the schema
defines. CI runs it against schema/v0.4.schema.json from mathlib-initiative/formalization.yaml,
pinned to a commit. Needs jsonschema and PyYAML.
"""
import json
import sys

import yaml
from jsonschema import Draft7Validator


def main(argv):
    if not 2 <= len(argv) <= 3:
        print(__doc__, file=sys.stderr)
        return 2
    with open(argv[1], encoding="utf-8") as f:
        schema = json.load(f)
    path = argv[2] if len(argv) == 3 else "formalization.yaml"
    with open(path, encoding="utf-8") as f:
        document = yaml.safe_load(f)
    Draft7Validator.check_schema(schema)
    errors = sorted(Draft7Validator(schema).iter_errors(document),
                    key=lambda e: [str(p) for p in e.absolute_path])
    for e in errors:
        where = "$" + "".join(f"[{p}]" if isinstance(p, int) else f".{p}" for p in e.absolute_path)
        print(f"{path} {where}: {e.message}", file=sys.stderr)
    if errors:
        print(f"{path}: {len(errors)} schema error(s)", file=sys.stderr)
        return 1
    print(f"{path} is valid against {schema.get('title', argv[1])}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
